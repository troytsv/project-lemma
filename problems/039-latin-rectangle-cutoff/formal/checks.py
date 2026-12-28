"""Reproduce the statement, original-board checks, negative cases and proof dependencies."""
from collections import Counter, defaultdict
from hashlib import sha256
import json
from pathlib import Path
import re
import sys
import time

import buildproof as t
from buildproof import FORMAL, PROBLEM, SHARED, digest, pinned, require
import evidence as e
import union_audit
import extra


def contracts(doc):
    records = json.loads((FORMAL / "batches.json").read_bytes())
    plan = records["tasks"]
    require(len(plan) == len(records["order"]) == 97 and plan.keys() == set(records["order"]),
            "incomplete test schedule")
    require(sum(r["errors"] for r in plan.values()) == 814, "diagnostic count")
    wanted = set()
    for name, row in plan.items():
        require(re.fullmatch("[a-z-]+/[A-Za-z0-9_]+", name) and
                {"-j1", "-DElab.async=false", "-DwarningAsError=true"} <= set(row["flags"]), name)
        script = FORMAL / "checks" / (name + ".lean.in")
        pinned(script, row["sha"])
        wanted.add(script)
    require(wanted == set((FORMAL / "checks").rglob("*.lean.in")), "extra or missing test")
    subjects = records["groups"]
    good = [r for group in subjects.values() for r in group["positive"]]
    changes = [r for group in subjects.values() for r in group["changed"]]
    require((len(subjects), len(good), len({r["theorem"] for r in good}), len(changes))
            == (15, 425, 422, 788), "case coverage")
    for group, rows in subjects.items():
        names = {r["theorem"] for r in rows["positive"]}
        require(len(names) == len(rows["positive"]) and names == {r["theorem"] for r in rows["changed"]}
                and len({r["id"] for r in rows["changed"]}) == len(rows["changed"]), group)
    return records, e.reader_inputs(doc, records)


def finite(out, env, expected):
    for name, filename in [("display", "physical.py"), ("fixtures", "fixtures/run.py")]:
        result = t.run([sys.executable, "-I", "-B", "-X", "utf8", PROBLEM / "verification" / filename],
                       out, env, out / (name + ".log"))
        require(sha256(result.encode()).hexdigest() == expected[name], f"changed controls {name}")
        print("PASS", name, len(result.splitlines()), "output lines", flush=True)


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


def program(build, key, flags, overlay, code, expected, ledger):
    view, tag = key.split("/")
    work = build.out / "checks" / view
    work.mkdir(parents=True, exist_ok=True)
    script = work / (tag + ".lean")
    with script.open("xb") as handle:
        handle.write(code)
    if sys.platform != "win32":
        flags = ["-M6144" if f.startswith("-M") else f for f in flags]
    setup = t.options(work, tag, overlay)
    call = [build.cmd[0], *flags, *setup, script.name]
    log = work / (tag + ".log")
    print("TEST", len(ledger) + 1, key, flush=True)
    start = time.monotonic()
    text = t.run(call, work, build.env, log, expected)
    row = dict(name=key, source=digest(script), output=digest(log), rc=expected, cmd=call,
               setup=digest(Path(setup[1])) if setup else None, elapsed=round(time.monotonic() - start, 3))
    ledger.append(row)
    with (build.out / "tests.jsonl").open("a", encoding="utf-8", newline="\n") as handle:
        print(json.dumps(row, sort_keys=True), file=handle)
    return text


def combined(build, ledger):
    names = sorted(build.modules)
    tables = union_audit.generate(names)
    results = {}
    for file, source in tables.items():
        n = Path(file).stem
        results[n] = program(build, "joint/" + n, build.cmd[1:] + t.AUDIT, build.overlay,
                             source.encode(), 0, ledger)
    summary = union_audit.verify(names, results["Closure"], results["Declarations"])
    print("PASS combined imports and kernel audit", summary["occurrences"], summary["names"], flush=True)
    return results, summary


def coverage(records, logs, labels):
    for group, rows in records["groups"].items():
        require({r["theorem"] for r in rows["positive"]} <= labels[group], f"missing axiom reports in {group}")
        if group in e.GROUPS:
            expected = [f"SHAPE {verdict} {r['id']} {r['theorem']}"
                        for field, verdict in (("positive", "match"), ("changed", "mismatch")) for r in rows[field]]
            require(logs[group + "/Shapes"].splitlines() == expected, f"unfolding cases {group}")
    require({n.removeprefix("Observed.") for n in labels["unified"] if n.startswith("Observed.")} ==
            {"inverse_test", "orientation", "order_distinct", "normalized", "simultaneous", "boundary"},
            "missing physical neighbors")
    require(logs["threshold/Direction"].splitlines() == [
        "FROZEN-SCORE true cutoff-uniform-order-iff LatinCutoff.uniform_order_iff",
        "FROZEN-SCORE false uniform-minimizer-direction LatinCutoff.uniform_order_iff"],
        "wrong score specialization")
    require(logs["rounding/Levels"].splitlines() ==
            ["TinyFixed bare=true applied=true", "TinyGeneral bare=false applied=true"],
            "level sensitivity")
    return {name: len(v) for name, v in labels.items()}


def challenge(check, label):
    try:
        check()
    except ValueError:
        return
    raise ValueError(f"accepted a bad {label}")


def controls(records, logs, doc, graphs, claims, text):
    key = "threshold/Changed"
    spec = records["tasks"][key]
    ok = logs[key]
    for label, bad, rc in [
            ("timeout", ok + "(deterministic) timeout\n", 1),
            ("memory", ok + "memory exception\n", 1),
            ("positive exit", ok, 0),
            ("missing rejection", ok.split("\n", 1)[1], 1),
            ("wrong failure", ok.replace("error:", "warning:", 1), 1)]:
        challenge(lambda: e.check_log(key, spec, bad, rc, None), label)
    direction = "threshold/Direction"
    swapped = logs[direction].replace("false", "true")
    challenge(lambda: e.check_log(direction, records["tasks"][direction], swapped, 0, None), "reversal")
    for n, dep in (("LatinCutoff.fixed_ray", "LatinSelect.RestrictionRate"),
                   ("LatinRound.producer", "LatinGrowth.Stage")):
        paths = json.loads(json.dumps(records["paths"]))
        paths["required"][n].append(dep)
        challenge(lambda: e.check_routes(graphs, paths, doc, claims), "provider dependency")
    for bad in (text.replace("REFEREE_MODULE ", "MISSED ", 1),
                text.replace("Classical.choice", "sorryAx", 1), text + "extra report\n"):
        challenge(lambda: e.check_reader(bad, doc, claims), "referee transcript")
    print("PASS 11 malformed evidence controls", flush=True)


def inspect(records, logs, labels, doc, combined_log, claims, text):
    checks = coverage(records, logs, labels)
    graphs = dict(standard=logs["unified/Closure"], rounded=logs["rounding/Closure"], joint=combined_log)
    links = e.check_routes(graphs, records["paths"], doc, claims)
    extra.test_forbidden(graphs, records["paths"], doc, claims)
    controls(records, logs, doc, graphs, claims, text)
    return checks, links


def audit(build, data):
    records, claims = contracts(build.doc)
    build.recheck()
    out = build.out
    ledger, logs, labels = [], {}, defaultdict(set)
    reader = referee_run(build, claims)
    tables, summary = combined(build, ledger)
    for key in records["order"]:
        spec = records["tasks"][key]
        script = FORMAL / "checks" / (key + ".lean.in")
        pinned(script, spec["sha"])
        overlay = build.overlay if spec["setup"] else None
        expected = int(spec["errors"] > 0)
        logs[key] = program(build, key, spec["flags"], overlay, script.read_bytes(), expected, ledger)
        view, tag = key.split("/")
        mark = out / "checks" / view / "direct.txt"
        markers = None
        if "direct" in spec:
            markers = mark.read_text(encoding="utf-8").splitlines()
        labels[view] |= e.check_log(key, spec, logs[key], expected, markers)
        print("PASS", key, spec["errors"], "diagnostics", ledger[-1]["elapsed"], "seconds", flush=True)
    checks, links = inspect(records, logs, labels, build.doc, tables["Closure"], claims, reader)
    require([r["name"] for r in ledger] == ["joint/Closure", "joint/Declarations", *records["order"]],
            "incomplete test ledger")
    for row in ledger:
        path = out / "checks" / row["name"]
        pinned(path.with_suffix(".lean"), row["source"])
        pinned(path.with_suffix(".log"), row["output"])
        if row["setup"]:
            pinned(path.with_suffix(".json"), row["setup"])
    build.recheck()
    return dict(compiled=digest(out / "build.jsonl"), objects=digest(out / "objects.json"),
                tests=digest(out / "tests.jsonl"), referee=digest(out / "referee.log"),
                labels=checks, routes=links, summary=summary, physical=data["physical"])
