"""Verify the public propositions, concrete examples and membership of the computation in the proof."""
from hashlib import sha256
import json
import sys
import time

import buildproof as t
from buildproof import FORMAL, PROBLEM, SHARED, digest, pinned, require
import evidence as e
import extra
import independent

TASKS = ["joint/" + n for n in ("Inventory", "Changed", "Literal", "Alias")]
ALIAS = ["CONTROL binder: kernel equality, expression metadata different",
         "ACCEPT same proof against original type", "REJECT same proof against False"]


def changed_program(changes):
    lines = ["import Lean", "import C16Sharp", "set_option autoImplicit false",
             "set_option maxHeartbeats 4500000", "namespace Adverse"]
    labels = []
    for i, row in enumerate(changes):
        tag = "Change" + str(i)
        label = tag + "_" + row["id"]
        lines.extend(["def " + tag + " : Prop := (\n  " + row["type"].replace("\n", "\n  ") + "\n)",
                      "run_cmd Lean.Elab.Command.liftTermElabM do",
                      "  let actual := (← Lean.getConstInfo " + chr(96) * 2 + row["theorem"] + ").type",
                      "  if ← Lean.Meta.withTransparency .all (Lean.Meta.isDefEq actual (Lean.mkConst "
                      + chr(96) * 2 + tag + ")) then",
                      '    throwError "alteration accepted ' + label + '"',
                      '  Lean.logInfo "REJECT ' + label + '"'])
        labels.append("REJECT " + label)
    return "\n".join(lines + ["end Adverse", ""]), labels


def contracts(doc):
    import referee_statements
    _, imports, claims = referee_statements.check_statement(PROBLEM)
    require(imports == ["C16Sharp"] and imports[0] == doc["order"][-1], "wrong statement import")
    independent_claims, edits = independent.spec()
    require(claims[:3] == independent_claims, "literal contracts changed")
    by_id = {c["id"]: c for c in claims}
    require(len(claims) == len(by_id) == len({c["theorem"] for c in claims}) == 28, "claim coverage")
    changes = json.loads((FORMAL / "alterations.json").read_bytes())
    require(len(changes) == len({(r["id"], r["type"]) for r in changes}) == 84, "alteration count")
    require({c["id"] for c in changes} == by_id.keys(), "untested claim")
    for row in changes:
        c = by_id[row["id"]]
        require(c["theorem"] == row["theorem"] and c["type"] != row["type"], "wrong target")
    for (key, old, new), row in zip(edits, changes[:len(edits)], strict=True):
        expected = by_id[key]["type"]
        require(expected.count(old) == 1 and row["id"] == key and row["type"] == expected.replace(old, new),
                f"wrong change for {key}")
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
    code, labels = changed_program(changes)
    require(code.encode() == (folder / "Changed.lean.in").read_bytes(), "wrong alteration program")
    require(labels == json.loads((FORMAL / "rejections.json").read_bytes()), "wrong altered labels")
    require((folder / "Literal.lean.in").read_bytes().count(b"\nexample ") == 51, "boundary coverage")
    return scripts, claims


def finite(out, env, expected):
    for name, filename in (("people", "physical.py"), ("residues", "residues.py")):
        result = t.run([sys.executable, "-I", "-B", "-X", "utf8", PROBLEM / "verification" / filename],
                       out, env, out / (name + ".log"))
        require(sha256(result.encode()).hexdigest() == expected[name], f"changed controls {name}")
        print("PASS", name, len(result.splitlines()), "output lines", flush=True)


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
               setup=None, elapsed=round(time.monotonic() - start, 3))
    ledger.append(row)
    with (build.out / "tests.jsonl").open("a", encoding="utf-8", newline="\n") as handle:
        print(json.dumps(row, sort_keys=True), file=handle)
    return text


def small_logs(logs):
    changes = json.loads((FORMAL / "rejections.json").read_bytes())
    for name, lines in (("Changed", changes), ("Literal", []), ("Alias", ALIAS)):
        expected = "".join(row + "\n" for row in lines)
        require(logs["joint/" + name] == expected, f"wrong evidence for {name}")


def challenge(check, *args):
    try:
        check(*args)
    except ValueError:
        return
    raise ValueError("accepted a damaged transcript")


def inspect(records, logs, doc, claims, reader):
    require(set(logs) == set(records["order"]), "missing test log")
    e.check_reader(reader, doc, claims)
    small_logs(logs)
    data = e.walk(logs["joint/Inventory"], doc)
    labels = e.attest(data, claims)
    routes = e.graph_checks(data, claims)
    names, theorems, upstream, copies = data["final"]
    summary = dict(occurrences=sum(data["counts"].values()), names=names, theorems=theorems,
                   upstream=upstream, copies=copies, fingerprints=e.fingerprint(data))
    print("PASS joint kernel audit", summary["occurrences"], names, theorems, upstream, copies)
    print("PASS 84 changed statements, 51 boundary examples and alias challenge")
    for bad in (reader.replace("REFEREE_MODULE ", "MISSED ", 1),
                reader.replace("Classical.choice", "sorryAx", 1), reader + "extra report\n"):
        challenge(e.check_reader, bad, doc, claims)
    changed = logs["joint/Changed"]
    for key, bad in (("Changed", changed.split("\n", 1)[1]), ("Literal", "timeout\n"),
                     ("Changed", changed.replace("REJECT", "ACCEPT", 1)),
                     ("Alias", logs["joint/Alias"].replace("False", "True"))):
        challenge(small_logs, {**logs, "joint/" + key: bad})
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
