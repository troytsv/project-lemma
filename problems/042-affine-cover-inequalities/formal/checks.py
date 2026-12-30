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

TASKS = (["joint/Inventory"] +
         ["joint/Levels" + str(j) for j in range(1,5)] +
         ["joint/Changed" + str(j) for j in range(1,9)] +
         ["history/" + n for n in "OriginalRank OriginalWitness OriginalClipped OriginalSchedule OriginalChain LPBound LPExtra".split()] +
         ["literal/" + n for n in "OriginalCases LPConsumer LPPhysical LinkBoards UniformBoards".split()] +
         ["paired/Reject" + n for n in "Floor Group Index Level Seats Total Copies Degree Four Minimum Rank Sharp Wide".split()] +
         ["history/" + n for n in "CopyTypes CoverTypes SharpTypes HitTypes LinkExact".split()] +
         ["trace/" + n for n in "TriangleCheck ChargeCheck TraceArgument OriginalTrace04Nonempty OriginalTrace05 OriginalTrace06 OriginalTrace07".split()] +
         ["edits/LinkFields"] + ["edits/Link" + str(j) for j in range(1,10)])


def field_controls():
    """Verify the exact local differences in the real-valued schedule formulas."""
    raw = (FORMAL / "checks/edits/LinkFields.lean.in").read_text(encoding="utf-8")
    edits = {
        "wrongStart": ("initial", "linear α ι 4", "linear α ι 5"),
        "wrongRank": ("schedule_line", "((t : ℝ)+1)", "((t : ℝ))"),
        "wrongPrice": ("schedule_line", "b r * M.card", "b r * P.card"),
        "wrongAbsence": ("schedule_line", "((P.card : ℝ) - k) ≤", "((P.card : ℝ) - t) ≤"),
        "wrongSigns": ("meeting_line", "((P.card : ℝ) - k) ≤", "((P.card : ℝ) + k) ≤"),
        "badScaling": ("low_le", "b (i+4) * s", "b (i+4) * (s+1)"),
        "wrongLoad": ("schedule_line", "linear α ι r", "wrongLoad α ι r")}
    def defn(name):
        key = "def " + name + " "
        require(raw.count(key) == 1, "definition " + name)
        return raw.split(key)[1].split("\n\n")[0]
    for name, (src, old, new) in edits.items():
        original = defn("Good_" + src)
        require(original.count(old) == 1 and original.replace(old, new) == defn("Bad_" + name), name)
    require(defn("linear").replace(") = 1)", ") = 0)") == defn("wrongLoad"), "load mutation")


def contracts(doc):
    import referee_statements
    _, imports, claims = referee_statements.check_statement(PROBLEM)
    require(imports == ["Paper042"] and doc["order"][-1] == imports[0], "wrong proof root")
    bindings = json.loads((FORMAL / "bindings.json").read_bytes())
    require(len(claims) == len({c["id"] for c in claims}) == len({c["theorem"] for c in claims})
            == len(bindings) == len({b["original"] for b in bindings}) == 39, "contract inventory")
    require(sum(b["levels"] > 0 for b in bindings) == 30, "universe coverage")
    for c, b in zip(claims, bindings, strict=True):
        target = ("Paper042." + c["id"].replace("-", "_")) if b["levels"] else b["original"]
        require(b["module"] in doc["proof"] and c["theorem"] == target, f"wrong target {target}")
    scripts = json.loads((FORMAL / "batches.json").read_bytes())
    require(scripts["order"] == TASKS and scripts["tasks"].keys() == set(TASKS), "test order")
    wanted = set()
    for name, record in scripts["tasks"].items():
        script = FORMAL / "checks" / (name + ".lean.in")
        pinned(script, record["sha"])
        require(record["errors"] == 0, "unexpected nonzero return")
        wanted.add(script)
    require(wanted == set((FORMAL / "checks").rglob("*.lean.in")), "unknown check")
    for key, (code, lines) in programs.batches(claims, bindings):
        require(code.encode() == (FORMAL / "checks" / (key + ".lean.in")).read_bytes() and
                scripts["tasks"][key]["expect"] == lines, f"wrong program for {key}")
    field_controls()
    return scripts, claims


def finite(out, env, expected):
    for name, filename in (("physical", "physical.py"), ("comparisons", "comparisons.py")):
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
    text = t.run(call, work, build.env, log)
    row = dict(name=key, source=digest(script), output=digest(log), rc=0, cmd=call,
               setup=digest(work / (tag + ".json")) if options else None, elapsed=round(time.monotonic() - start, 3))
    ledger.append(row)
    with (build.out / "tests.jsonl").open("a", encoding="utf-8", newline="\n") as handle:
        print(json.dumps(row, sort_keys=True), file=handle)
    return text


def small_logs(logs, claims):
    records = json.loads((FORMAL / "batches.json").read_bytes())["tasks"]
    require(logs.keys() == records.keys() == set(TASKS), "missing test logs")
    totals = {"REFUTE": 0, "STRUCT": 0, "REJECT": 0, "MATCH": 0, "EXACT": 0}
    negatives = 0
    for key, row in records.items():
        if key == "joint/Inventory":
            require(row["expect"] is None, key)
            continue
        text = logs[key]
        require(text == row["expect"], f"wrong output for {key}")
        for line in text.splitlines():
            verb = line.split()[0]
            require(verb in totals, f"unexpected result {verb}")
            totals[verb] += 1
            negatives += int(verb == "MATCH" and line.endswith(" false"))
    require(totals == {"REFUTE": 5, "STRUCT": 15, "REJECT": 96, "MATCH": 86, "EXACT": 36}
            and negatives == 33, "test totals")
    require(len(claims) == 39 and 96 + negatives + 15 + 5 == 149, "change inventory")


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
    print("PASS 39 exact originals, 149 changes including repeats: 129 kernel, 5 refuted, 15 structural")
    for bad in (reader.replace("REFEREE_MODULE ", "MISSED ", 1),
                reader.replace("Classical.choice", "sorryAx", 1), reader + "extra report\n"):
        challenge(e.check_reader, bad, doc, claims)
    changed = logs["joint/Changed1"]
    for key, bad in (("joint/Changed1", changed.split("\n", 1)[1]),
                     ("literal/LinkBoards", "timeout\n"),
                     ("joint/Changed1", changed.replace("REJECT", "ACCEPT", 1)),
                     ("trace/TriangleCheck", logs["trace/TriangleCheck"].replace("REFUTE", "TIMEOUT", 1)),
                     ("edits/LinkFields", logs["edits/LinkFields"].replace("STRUCT", "MATCH", 1)),
                     ("joint/Levels1", logs["joint/Levels1"].replace("MATCH", "FAIL", 1))):
        challenge(small_logs, {**logs, key: bad}, claims)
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
        print("PASS", key, 0, "diagnostics", ledger[-1]["elapsed"], "seconds", flush=True)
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
                changes=dict(kernel=129, refuted=5, structural=15, occurrences=149, repeats=True))
