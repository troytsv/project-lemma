"""Verify the public propositions, concrete examples and membership of the computation in the proof."""
from hashlib import sha256
import json
import sys
import time

import buildproof as t
from buildproof import FORMAL, PROBLEM, SHARED, digest, pinned, require
import evidence as e
import extra
import programs

NEGATIVE = {
    "reader/WrongCoefficient": ("3821", "3820"),
    "reader/WrongSize": ("6 ≤", "5 ≤"),
    "reader/WrongComplement": ("61 ≤", "62 ≤"),
}
TASKS = (["joint/Inventory"] +
         ["joint/Levels" + str(j) for j in range(1, 4)] +
         ["joint/Changed" + str(j) for j in range(1, 7)] +
         ["reader/Client", *NEGATIVE])


def controls(scripts):
    """Require the very same three examples with exactly one change apiece."""
    folder = FORMAL / "checks"
    header, *examples = (folder / "reader/Client.lean.in").read_text(encoding="utf-8").strip().split("\n\n")
    for (name, (old, new)), body in zip(NEGATIVE.items(), examples, strict=True):
        require(body.count(old) == 1 and old != new, name)
        expected = header + "\n\n" + body.replace(old, new) + "\n"
        require((folder / (name + ".lean.in")).read_bytes() == expected.encode(), f"bad negative {name}")
        require("error: " in scripts["tasks"][name]["expect"], f"missing diagnostic {name}")


def contracts(doc):
    import referee_statements
    _, imports, claims = referee_statements.check_statement(PROBLEM)
    require(imports == ["Paper053"] and doc["order"][-1] == imports[0], "wrong proof root")
    bindings = json.loads((FORMAL / "bindings.json").read_bytes())
    require(len(claims) == len({c["id"] for c in claims}) == len({c["theorem"] for c in claims})
            == len(bindings) == len({b["original"] for b in bindings}) == 29, "contract inventory")
    require(sum(b["levels"] > 0 for b in bindings) == 14, "universe coverage")
    for c, b in zip(claims, bindings, strict=True):
        target = ("Paper053." + c["id"].replace("-", "_")) if b["levels"] else b["original"]
        require(b["module"] in doc["proof"] and c["theorem"] == target, f"wrong target {target}")
    scripts = json.loads((FORMAL / "batches.json").read_bytes())
    require(scripts["order"] == TASKS and scripts["tasks"].keys() == set(TASKS), "test order")
    wanted = set()
    for name, record in scripts["tasks"].items():
        script = FORMAL / "checks" / (name + ".lean.in")
        pinned(script, record["sha"])
        require(record["errors"] == int(name in NEGATIVE), "unexpected nonzero return")
        wanted.add(script)
    require(wanted == set((FORMAL / "checks").rglob("*.lean.in")), "unknown check")
    for key, (code, lines) in programs.batches(claims, bindings):
        require(code.encode() == (FORMAL / "checks" / (key + ".lean.in")).read_bytes() and
                scripts["tasks"][key]["expect"] == lines, f"wrong program for {key}")
    controls(scripts)
    return scripts, claims


def finite(out, env, expected):
    path = PROBLEM / "verification/examples.py"
    result = t.run([sys.executable, "-I", "-B", "-X", "utf8", path],
                   out, env, out / "examples.log")
    require(expected == {"examples": sha256(result.encode()).hexdigest()}, "changed controls")
    print("PASS examples", len(result.splitlines()), "output lines", flush=True)


def referee_run(build, claims):
    out = build.out
    binary = [*build.cmd, *t.AUDIT]
    sheet = PROBLEM / "Statement.lean"
    cmd = [*binary, *t.options(out / "setup", "Statement", build.overlay), sheet]
    t.clean_lean("statement sheet", t.run(cmd, out, build.env, out / "statement.log"))
    command = [sys.executable, "-E", "-s", "-B", "-X", "utf8", SHARED / "referee_replay.py",
               FORMAL / "theorem-contracts.json", "--", *binary,
               *t.options(out / "setup", "PublicationGate", build.overlay)]
    env, target = extra.referee_context(build.env)
    text = t.run(command, out, env, out / "referee.log")
    e.check_reader(text, build.doc, claims)
    extra.compare_receipt(target, text)
    print(text, end="", flush=True)
    return text


def program(build, key, code, ledger):
    view, tag = key.split("/")
    work = build.out / "checks" / view
    work.mkdir(parents=True, exist_ok=True)
    script = work / (tag + ".lean")
    with script.open("xb") as handle:
        handle.write(code)
    options = t.options(work, tag, build.overlay)
    call = [*build.cmd, *t.AUDIT, *options, script.name]
    log = work / (tag + ".log")
    print("TEST", len(ledger) + 1, key, flush=True)
    start = time.monotonic()
    rc = int(key in NEGATIVE)
    text = t.run(call, work, build.env, log, rc)
    row = dict(name=key, source=digest(script), output=digest(log), rc=rc, cmd=call,
               setup=digest(work / (tag + ".json")) if options else None, elapsed=round(time.monotonic() - start, 3))
    ledger.append(row)
    with (build.out / "tests.jsonl").open("a", encoding="utf-8", newline="\n") as handle:
        print(json.dumps(row, sort_keys=True), file=handle)
    return text


def small_logs(logs, claims):
    records = json.loads((FORMAL / "batches.json").read_bytes())["tasks"]
    require(logs.keys() == records.keys() == set(TASKS), "missing test logs")
    for key in TASKS[1:]:
        require(logs[key] == records[key]["expect"], f"unexpected output in {key}")
    for label, count, prefix in (("Levels", 3, "MATCH"), ("Changed", 6, "REJECT")):
        rows = [line for i in range(1, count + 1) for line in logs[f"joint/{label}{i}"].splitlines()]
        require(len(rows) == len(claims) == 29 and len(set(rows)) == 29 and
                all(row.startswith(prefix + " " + c["id"] + " ") for row, c in zip(rows, claims)),
                f"partial {label} report")
    require(not logs["reader/Client"], "unexpected output for working controls")


def challenge(check, *args):
    try:
        check(*args)
    except ValueError:
        return
    raise ValueError("accepted a damaged transcript")


def inspect(records, logs, doc, claims, reader):
    require(set(logs) == set(records["order"]), "missing test log")
    e.check_reader(reader, doc, claims)
    small_logs(logs, claims)
    data = e.walk(logs["joint/Inventory"], doc)
    labels = e.attest(data, claims)
    routes = e.graph_checks(data, claims)
    names, theorems, upstream, copies = data["final"]
    summary = dict(occurrences=sum(data["counts"].values()), names=names, theorems=theorems,
                   upstream=upstream, copies=copies, fingerprints=e.fingerprint(data))
    print("PASS joint kernel audit", summary["occurrences"], names, theorems, upstream, copies)
    print("PASS 29 exact originals, 29 kernel rejections and three direct rejections")
    for bad in (reader.replace("REFEREE_MODULE ", "MISSED ", 1),
                reader.replace("Classical.choice", "sorryAx", 1), reader + "extra report\n"):
        challenge(e.check_reader, bad, doc, claims)
    for key in TASKS[1:]:
        text = logs[key]
        challenge(small_logs, {**logs, key: text + "timeout\n"}, claims)
        if text:
            challenge(small_logs, {**logs, key: text.split("\n", 1)[1]}, claims)
    print("PASS malformed evidence controls")
    return labels, routes, summary


def audit(build, data):
    records, claims = contracts(build.doc)
    build.recheck()
    out = build.out
    ledger, logs = [], {}
    reader = referee_run(build, claims)
    for key in records["order"]:
        spec = records["tasks"][key]
        script = FORMAL / "checks" / (key + ".lean.in")
        pinned(script, spec["sha"])
        logs[key] = program(build, key, script.read_bytes(), ledger)
        if key != "joint/Inventory":
            require(logs[key] == spec["expect"], f"unexpected result for {key}")
        print("PASS", key, spec["errors"], "diagnostics", ledger[-1]["elapsed"], "seconds", flush=True)
    labels, links, summary = inspect(records, logs, build.doc, claims, reader)
    require([r["name"] for r in ledger] == records["order"], "incomplete test ledger")
    for row in ledger:
        path = out / "checks" / row["name"]
        pinned(path.with_suffix(".lean"), row["source"])
        pinned(path.with_suffix(".log"), row["output"])
        if row["setup"]:
            pinned(path.with_suffix(".json"), row["setup"])
    build.recheck()
    return dict(compiled=digest(out / "build.jsonl"), objects=digest(out / "objects.json"),
                tests=digest(out / "tests.jsonl"), referee=digest(out / "referee.log"),
                labels=labels, routes=links, summary=summary, physical=data["physical"],
                changes=dict(kernel=29, direct=3))
