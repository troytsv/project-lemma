"""Verify the public propositions, concrete examples and proof dependencies."""
from hashlib import sha256
import json
import sys
import time

import buildproof as t
from buildproof import FORMAL, PROBLEM, SHARED, digest, pinned, require
import evidence as e
import extra
import programs

TASKS = ["joint/" + n for n in ("Inventory", "Levels", "Changed", "Literal")]


def contracts(doc):
    import referee_statements
    _, imports, claims = referee_statements.check_statement(PROBLEM)
    require(imports == ["Paper043V2"] and doc["order"][-1] == imports[0], "wrong proof root")
    bindings = json.loads((FORMAL / "bindings.json").read_bytes())
    require(len(claims) == len({c["id"] for c in claims}) == len({c["theorem"] for c in claims})
            == len(bindings) == len({b["original"] for b in bindings}) == 19, "contract inventory")
    require(sum(b["levels"] > 0 for b in bindings) == 15, "universe coverage")
    require(sum(1 + len(b.get("also", [])) for b in bindings) == 29, "alteration coverage")
    for c, b in zip(claims, bindings, strict=True):
        target = ("Paper043." + c["id"].replace("-", "_")) if b["levels"] else b["original"]
        require(b["module"] in doc["proof"] and c["theorem"] == target, f"wrong target {target}")
    scripts = json.loads((FORMAL / "batches.json").read_bytes())
    require(scripts["order"] == TASKS and scripts["tasks"].keys() == set(TASKS), "test order")
    wanted = set()
    for name, record in scripts["tasks"].items():
        script = FORMAL / "checks" / (name + ".lean.in")
        pinned(script, record["sha"])
        require(record["errors"] == 0, "unexpected nonzero return")
        wanted.add(script)
    folder = FORMAL / "checks/joint"
    require(wanted == set((FORMAL / "checks").rglob("*.lean.in")), "unknown check")
    for name in ("Levels", "Changed"):
        code, _ = programs.generate(claims, bindings, name == "Changed")
        require(code.encode() == (folder / (name + ".lean.in")).read_bytes(), f"wrong program for {name}")
    require((folder / "Literal.lean.in").read_bytes().count(b"\nexample ") == 19, "boundary coverage")
    return scripts, claims


def finite(out, env, expected):
    require(set(expected) == {"examples"}, "unexpected example control")
    program = PROBLEM / "verification" / "examples.py"
    result = t.run([sys.executable, "-I", "-B", "-X", "utf8", program],
                   out, env, out / "examples.log")
    require(sha256(result.encode()).hexdigest() == expected["examples"], "changed examples")
    print("PASS examples", len(result.splitlines()), "output lines", flush=True)


def referee_run(build, claims):
    out = build.out
    binary = [*build.cmd, *t.AUDIT]
    sheet = PROBLEM / "Statement.lean"
    cmd = [*binary, sheet]
    t.clean_lean("statement sheet", t.run(cmd, out, build.env, out / "statement.log"))
    command = [sys.executable, "-E", "-s", "-B", "-X", "utf8", SHARED / "referee_replay.py",
               FORMAL / "theorem-contracts.json", "--", *binary]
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
    call = [*build.cmd, *t.AUDIT, script.name]
    log = work / (tag + ".log")
    print("TEST", len(ledger) + 1, key, flush=True)
    start = time.monotonic()
    text = t.run(call, work, build.env, log)
    row = dict(name=key, source=digest(script), output=digest(log), rc=0, cmd=call,
               elapsed=round(time.monotonic() - start, 3))
    ledger.append(row)
    with (build.out / "tests.jsonl").open("a", encoding="utf-8", newline="\n") as handle:
        print(json.dumps(row, sort_keys=True), file=handle)
    return text


def small_logs(logs, claims):
    bindings = json.loads((FORMAL / "bindings.json").read_bytes())
    for name in ("Levels", "Changed"):
        _, expected = programs.generate(claims, bindings, name == "Changed")
        require(logs["joint/" + name] == expected, f"wrong evidence for {name}")
    require(logs["joint/Literal"] == "", "diagnostics in expanded statements")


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
    print("PASS 19 exact originals, 29 changed statements and 19 literal checks")
    for bad in (reader.replace("REFEREE_MODULE ", "MISSED ", 1),
                reader.replace("Classical.choice", "sorryAx", 1), reader + "extra report\n"):
        challenge(e.check_reader, bad, doc, claims)
    changed = logs["joint/Changed"]
    for key, bad in (("Changed", changed.split("\n", 1)[1]), ("Literal", "timeout\n"),
                     ("Changed", changed.replace("REJECT", "ACCEPT", 1)),
                     ("Levels", logs["joint/Levels"].replace("MATCH", "FAIL", 1))):
        challenge(small_logs, {**logs, "joint/" + key: bad}, claims)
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
        print("PASS", key, 0, "diagnostics", ledger[-1]["elapsed"], "seconds", flush=True)
    labels, links, summary = inspect(records, logs, build.doc, claims, reader)
    require([r["name"] for r in ledger] == records["order"], "incomplete test ledger")
    for row in ledger:
        path = out / "checks" / row["name"]
        pinned(path.with_suffix(".lean"), row["source"])
        pinned(path.with_suffix(".log"), row["output"])
    build.recheck()
    return dict(compiled=digest(out / "build.jsonl"), objects=digest(out / "objects.json"),
                tests=digest(out / "tests.jsonl"), referee=digest(out / "referee.log"),
                labels=labels, routes=links, summary=summary, physical=data["physical"])
