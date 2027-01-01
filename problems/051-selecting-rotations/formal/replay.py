"""Verify the selected rotations proof, dependencies and controls. Adapted from 048."""
import argparse
from contextlib import chdir, redirect_stderr, redirect_stdout
import os
import runpy
import tempfile
import traceback
from hashlib import sha256
import json
from pathlib import Path
import sys
import time

FORMAL = Path(__file__).resolve().parent
PROBLEM = FORMAL.parent
DRIVER_HASH = sha256(Path(__file__).read_bytes()).hexdigest()
MAP_HASH = "6f1a2970e9dedb5c896f65385ee71cb23c2ab70f6518871ff6e31c3beedf6307"
HEADER = "PASS 19 modules, 4 direct Mathlib imports, 53 contracts and 53 named alterations"
FINAL = "PASS 051 | 19 modules | 53 contracts | 53 alterations | 16 direct rejections"
TESTS = ("ClientExact", "Model", "CompareTypes", "WrongExact", "WrongBudget", "Inventory")
NEGATIVE = ("WrongExact", "WrongBudget")
REQUIRED = (
    ("full-budget", "RotationCount.Stride.full_budget", "ShiftConclusion"),
    ("budget", "Faults.budget", "ShiftGuarantee"),
    ("simultaneous", "RotationCount.Stride.simultaneous", "ShiftConclusion"),
    ("all-sets", "RotationCount.Stride.loss_profile", "ShiftSurvival"),
    ("physical", "RotationCount.Stride.literal", "ShiftResult"),
    ("parity-iff", "RotationCount.Stride.Parity.triple_iff", "ShiftObstruction"),
    ("hits", "Faults.enough", "ShiftLoads"),
    ("per-phase", "Faults.per_phase", "ShiftLoads"),
    ("total", "Faults.total", "ShiftLoads"),
    ("uniform", "Faults.uniform", "ShiftGuarantee"),
    ("prefix", "Faults.attain", "ShiftGuarantee"),
    ("prefix-size", "Faults.prefix_size", "ShiftGuarantee"),
    ("class-deletion", "Classes.resilient", "ShiftClasses"),
    ("class-distinct", "Classes.different", "ShiftClasses"),
    ("class-cost", "Classes.expense", "ShiftClasses"),
    ("read-shift", "RotationCount.Stride.read_shift", "ShiftPair"),
    ("pair-essential", "RotationCount.Stride.pair_essential", "ShiftPair"),
    ("pair-rank", "RotationCount.Stride.pair_rank", "ShiftPair"),
    ("jump", "RotationCount.Stride.Parity.jump", "ShiftParity"),
    ("columns", "RotationCount.Stride.Parity.columns", "ShiftParity"),
    ("period-six", "RotationCount.Stride.Parity.repeatE", "ShiftParity"),
    ("read-three", "RotationCount.Stride.Parity.read_three", "ShiftParity"),
    ("three-cover", "RotationCount.Stride.Parity.covers", "ShiftParity"),
    ("two-checks", "RotationCount.Stride.Parity.firstTwo", "ShiftTriple"),
    ("triple-essential", "RotationCount.Stride.Parity.triple_essential", "ShiftTriple"),
    ("triple-rank", "RotationCount.Stride.Parity.triple_rank", "ShiftTriple"),
    ("same-codim", "RotationCount.Stride.same_codim", "ShiftSlices"),
    ("chosen-hits", "RotationCount.Stride.prescribed_hits", "ShiftSlices"),
    ("row-hit", "RotationCount.Stride.row_hit", "ShiftSlices"),
    ("row-test", "RotationCount.Stride.test", "ShiftSlices"),
    ("row-cost", "RotationCount.Stride.cost", "ShiftSlices"),
    ("oriented", "RotationCount.Stride.separates", "ShiftSlices"),
    ("minimum-hits", "RotationCount.Stride.worst", "ShiftSlices"),
    ("realize", "RotationCount.Stride.realize", "ShiftSlices"),
    ("one", "RotationCount.Stride.one", "ShiftResult"),
    ("two", "RotationCount.Stride.two", "ShiftResult"),
    ("three", "RotationCount.Stride.Parity.three", "ShiftResult"),
    ("plan", "RotationCount.Stride.prescribed", "ShiftResult"),
    ("tower", "RotationCount.Stride.tower", "ShiftResult"),
    ("counted", "RotationCount.Stride.counted", "ShiftSurvival"),
    ("upgrade", "RotationCount.Stride.upgrade", "ShiftSurvival"),
    ("rotations", "three_times_power", "TripleExact"),
    ("original", "target", "TripleExact"),
    ("rotation-iff", "rotated_iff", "TripleExact"),
    ("upper", "upper", "TripleUpper"),
    ("witness", "attained", "TripleAttain"),
    ("period", "periodPow", "TripleBasics"),
    ("difference", "diffPow", "TripleBasics"),
    ("height", "lastIndex", "TripleBasics"),
    ("phase-period", "period3", "TripleHead"),
    ("phase", "findHead", "TripleHead"),
    ("same-phase", "same_phase", "TripleCollision"),
    ("collision", "no_collision", "TripleCollision"),
)
CLIENT = (
    "SpaceTest.shared",
    "SpaceTest.full",
    "SpaceTest.test48",
    "SpaceTest.different48",
    "TriplePeriod.Faults.per_phase",
    "TriplePeriod.Faults.total",
    "TriplePeriod.Faults.attain",
    "TriplePeriod.Faults.budget",
    "TriplePeriod.Classes.resilient",
    "TriplePeriod.Classes.different",
    "TriplePeriod.Classes.expense",
    "TriplePeriod.RotationCount.Stride.pair_essential",
    "TriplePeriod.RotationCount.Stride.pair_rank",
    "TriplePeriod.RotationCount.Stride.Parity.jump",
    "TriplePeriod.RotationCount.Stride.Parity.columns",
    "TriplePeriod.RotationCount.Stride.Parity.covers",
    "TriplePeriod.RotationCount.Stride.Parity.triple_rank",
    "TriplePeriod.RotationCount.Stride.Parity.triple_essential",
    "TriplePeriod.RotationCount.Stride.Parity.triple_iff",
    "TriplePeriod.RotationCount.Stride.prescribed_hits",
    "TriplePeriod.RotationCount.Stride.row_hit",
    "TriplePeriod.RotationCount.Stride.worst",
    "TriplePeriod.RotationCount.Stride.separates",
    "TriplePeriod.RotationCount.Stride.prescribed",
    "TriplePeriod.RotationCount.Stride.tower",
    "TriplePeriod.RotationCount.Stride.literal",
    "TriplePeriod.RotationCount.Stride.upgrade",
    "TriplePeriod.RotationCount.Stride.loss_profile",
    "TriplePeriod.RotationCount.Stride.simultaneous",
    "TriplePeriod.RotationCount.Stride.full_budget",
)
WITNESS = ("chooseShift", "short_test", "covers_checks", "onto_checks")
EXAMPLES = [
    "lengths 3, 6, 9 and 12: all words covered, each index can be the only hit",
    "lengths 12 and 18: even jump order and odd row count fail separately",
    "lengths 24 and 36: interleaved rows and a jump of order nine",
    "length 48: two sets of 36, equal phase totals, worst hits 3 and 0",
]


def unique(pairs):
    obj = dict(pairs)
    if len(obj) != len(pairs):
        raise ValueError("duplicate JSON key")
    return obj


def read_checked():
    def fixed(path, expected):
        if not path.is_file() or path.resolve() != path:
            raise ValueError(f"not a plain file: {path.name}")
        data = path.read_bytes()
        if sha256(data).hexdigest() != expected:
            raise ValueError(f"changed input: {path.name}")
        return data

    if not __debug__ or sys.version_info < (3, 11) or not sys.flags.isolated or not sys.flags.dont_write_bytecode:
        raise ValueError("use Python 3.11+ with -I -B and without -O")
    doc = json.loads(fixed(FORMAL / "sources.json", MAP_HASH), object_pairs_hook=unique)
    for rel, value in doc["checks"].items():
        fixed(PROBLEM / rel, value)
    return doc


# Verify the local imports before loading any of their code.
read_checked()
sys.path.insert(0, str(FORMAL))
import buildproof as t
import evidence
import extra
from buildproof import require

for local_module in (t, evidence, extra):
    require(Path(local_module.__file__).resolve() == FORMAL / (local_module.__name__ + ".py"),
            "unexpected replay module")


def check_claims(claims):
    actual = [(c["id"], c["theorem"]) for c in claims]
    required = [(name, "TriplePeriod." + theorem) for name, theorem, _ in REQUIRED]
    require(actual == required, "incomplete, misdirected or reordered claim inventory")


def inputs():
    doc, modules = t.inventory()
    require(doc == read_checked() and t.SOURCE_MAP == MAP_HASH, "source drift")
    import referee_statements
    _, roots, claims = referee_statements.check_statement(PROBLEM)
    require(roots == ["ShiftConclusion"] and roots[0] == doc["order"][-1], "unexpected root")
    check_claims(claims)
    edits = json.loads((FORMAL / "alterations.json").read_bytes(), object_pairs_hook=unique)
    require(edits.keys() == {c["id"] for c in claims}, "missing or extra alteration")
    require(set(doc["test_imports"]) == set(TESTS) - {"CompareTypes"}, "audit program inventory")
    raw = (FORMAL / "audit/rejections.txt").read_text(encoding="utf-8")
    wrong = [f"WrongExact.lean:{line}:2: error: Type mismatch" for line in (25, 36, 47, 58, 69, 80)]
    wrong.extend(f"WrongExact.lean:{line}:{column}: error: Application type mismatch: The argument"
                 for line, column in ((90, 20), (95, 20), (100, 15)))
    wrong.append("WrongExact.lean:105:2: error: Type mismatch")
    wrong.extend(f"WrongBudget.lean:{line}:2: error: Type mismatch" for line in (18, 26, 34, 42, 50, 58))
    require([line for line in raw.splitlines() if "error:" in line] == wrong
            and raw.count("but is expected to have type") == 16, "wrong application or type diagnostics")
    code, expected = comparisons(claims, edits)
    require(t.import_list(code.decode(), "CompareTypes") == doc["generated_imports"]["CompareTypes"],
            "comparison imports")
    return doc, modules, claims, code, expected


def comparisons(claims, edits):
    # Kernel comparisons supplement the shared referee's elaborator checks.
    source = ["""import Lean
import ShiftConclusion
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 4096
namespace RotationComparison
open Lean

def checkRotationType (source target : Name) (yes : Bool) : Elab.Term.TermElabM Unit := do
  let .thmInfo c ← getConstInfo source | throwError "expected theorem {source}"
  let .defnInfo d ← getConstInfo target | throwError "expected proposition {target}"
  unless c.levelParams.isEmpty && d.levelParams.isEmpty do throwError "unexpected universe {source}"
  let .ok matchesType := Kernel.isDefEq (← getEnv) {} c.type (mkConst target)
    | throwError "kernel error at {source}"
  unless matchesType == yes do throwError "unexpected kernel decision at {source}"
"""]
    expected = []
    for i, c in enumerate(claims):
        key, q, prop = c["id"], c["theorem"], c["type"]
        before, after = edits[key]
        require(before and before != after and prop.count(before) == 1, f"ambiguous edit {key}")
        for label, ty in (("MATCH", prop), ("REJECT", prop.replace(before, after))):
            name = label + str(i)
            line = f"{label} {key} {q}"
            source.extend([f"def {name} : Prop := (", *("  " + s for s in ty.splitlines()), ")"])
            if label == "MATCH":
                source.append(f"example : {name} := @{q}")
            tick = chr(96) * 2
            source.extend(["run_cmd Lean.Elab.Command.liftTermElabM do",
                           f"  checkRotationType {tick}{q} {tick}{name} {str(label == 'MATCH').lower()}",
                           f'  IO.println "{line}"', ""])
            expected.append(line)
    source.extend(["end RotationComparison", ""])
    return "\n".join(source).encode(), expected


def check_examples(text):
    require(text == "\n".join(EXAMPLES) + "\n", "unexpected physical example results")


def examples(out, env):
    cmd = [sys.executable, "-I", "-B", "-X", "utf8", PROBLEM / "verification/examples.py"]
    check_examples(t.run(cmd, out, env, out / "examples.log"))
    print("PASS examples", len(EXAMPLES), "output lines", flush=True)


def test_source(name, code):
    if name == "CompareTypes":
        return code
    return (FORMAL / "audit" / (name + ".lean.in")).read_bytes()


def small_logs(logs, expected):
    import referee
    client = logs["ClientExact"]
    reports = referee.parse_axiom_reports(client)
    require(tuple(reports) == CLIENT and len(client.splitlines()) == len(CLIENT), "client axiom inventory")
    for name, axioms in reports.items():
        required = {"propext", "Quot.sound"}
        if name != "TriplePeriod.RotationCount.Stride.row_hit":
            required.add("Classical.choice")
        require(axioms == required, f"client axioms for {name}")
    require(logs["Model"].splitlines() == ["WITNESS " + name for name in WITNESS],
            "wrong construction statements")
    require(logs["CompareTypes"].splitlines() == expected, "missing or wrong kernel comparison")
    rejection = (FORMAL / "audit/rejections.txt").read_text(encoding="utf-8")
    first, second = rejection.split("WrongBudget.lean:18:2:", 1)
    require(logs["WrongExact"] == first and logs["WrongBudget"] == "WrongBudget.lean:18:2:" + second,
            "direct diagnostics differ from the expected rejected propositions")


def must_fail(test, *args):
    try:
        test(*args)
    except ValueError:
        return
    raise ValueError("accepted damaged evidence")


def inspect(doc, claims, expected, reader, logs, revision):
    require(set(logs) == set(TESTS), "missing test log")
    small_logs(logs, expected)
    counts, reports = evidence.reader(reader, doc, claims, revision)
    data = evidence.walk(logs["Inventory"], doc, counts)
    labels = evidence.attest(data, claims, reports)
    owners = {"TriplePeriod." + theorem: module for _, theorem, module in REQUIRED}
    routes = evidence.proof_paths(data, claims, owners)
    root = "TriplePeriod.three_times_power"
    used = {m for name in evidence.ROOTS for m in labels[name]["owners"]}
    require(used == doc["proof"].keys(), "unused proof module across the four conclusions")
    require(set(labels[root]["owners"]) == set(doc["order"][:7]), "048 proof dependency drift")
    must_fail(check_claims, claims[:-1])
    must_fail(evidence.reader, reader.replace("REFEREE_MODULE ", "MISSING ", 1), doc, claims, revision)
    must_fail(evidence.reader, reader.replace("Classical.choice", "sorryAx", 1), doc, claims, revision)
    must_fail(evidence.reader, reader + "extra report\n", doc, claims, revision)
    for name, bad in (("WrongExact", "timeout\n"), ("WrongExact", logs["WrongExact"].split("\n", 1)[1]),
                      ("WrongBudget", ""), ("ClientExact", logs["ClientExact"].split("\n", 1)[1]),
                      ("Model", ""), ("CompareTypes", logs["CompareTypes"].replace("REJECT", "MATCH", 1))):
        must_fail(small_logs, {**logs, name: bad}, expected)
    must_fail(evidence.route, {**data["tags"]["BODY"], root: set()}, root, "TriplePeriod.target")
    for name, target in ((evidence.ROOTS[0], "TriplePeriod.Faults.budget"),
                         (evidence.ROOTS[-1], "TriplePeriod.RotationCount.Stride.Parity.covers")):
        must_fail(evidence.route, {**data["tags"]["BODY"], name: set()}, name, target)
    return dict(declarations=counts, labels=labels, paths=routes, fingerprints=evidence.fingerprint(data),
                totals=data["final"], axioms=reports)


def referee_log(cmd, out, env):
    """Run the repository CLI in this serial driver, with Lean still isolated."""
    import formal_gate, referee, referee_statements
    script = t.SHARED / "referee_replay.py"
    require(sys.flags.isolated and sys.flags.dont_write_bytecode and sys.flags.utf8_mode,
            "use python3 -I -B -X utf8")
    log = out / "referee.log"
    argv, environ, tempdir = sys.argv, dict(os.environ), tempfile.tempdir
    saved = {m.__name__: m for m in (formal_gate, referee, referee_statements)}
    status = 0

    def set_env(values):
        for key in set(os.environ) - set(values):
            del os.environ[key]
        for key, value in values.items():
            if os.environ.get(key) != value:
                os.environ[key] = value

    # Both streams share one file, including argparse diagnostics on failure.
    with (log.open("x", encoding="utf-8", buffering=1) as stream, chdir(out),
          redirect_stdout(stream), redirect_stderr(stream)):
        try:
            sys.argv = [str(script), str(FORMAL / "theorem-contracts.json"), "--", *map(str, cmd)]
            set_env(env)
            tempfile.tempdir = env["TMPDIR"]
            # Import the referee tools afresh from the same scripts directory.
            for name in saved:
                del sys.modules[name]
            runpy.run_path(str(script), run_name="__main__")
        except SystemExit as exc:
            status = 0 if exc.code is None else exc.code
            if not isinstance(status, int):
                print(status, file=sys.stderr)
                status = 1
        except Exception:
            traceback.print_exc()
            status = 1
        finally:
            sys.modules.update(saved)
            sys.argv, tempfile.tempdir = argv, tempdir
            set_env(environ)
    text = log.read_bytes().decode("utf-8").replace("\r\n", "\n")
    require(status == 0, f"{log.name}: exit code {status}\n{text}")
    return text


def audit(build, claims, code, expected):
    out = build.out
    cmd = [*build.cmd, *t.AUDIT]
    build.recheck()
    text = t.run([*cmd, PROBLEM / "Statement.lean"], out, build.env, out / "statement.log")
    t.clean_lean("statement sheet", text)
    env, target = extra.referee_context(build.env)
    revision = target[0] if target else "local objects; source-to-object provenance not inferred"
    reader = referee_log(cmd, out, env)
    extra.compare_receipt(target, reader)
    evidence.reader(reader, build.doc, claims, revision)
    print(reader, end="", flush=True)
    work = out / "checks"
    work.mkdir()
    logs, ledger = {}, []
    for i, name in enumerate(TESTS, 1):
        source = work / (name + ".lean")
        contents = test_source(name, code)
        with source.open("xb") as stream:
            stream.write(contents)
        require(source.read_bytes() == contents, f"changed client {name}")
        log = source.with_suffix(".log")
        call = [*cmd, source.name]
        rc = int(name in NEGATIVE)
        print("TEST", i, name, flush=True)
        start = time.monotonic()
        logs[name] = t.run(call, work, build.env, log, rc)
        row = dict(name=name, cmd=call, source=t.digest(source), rc=rc, output=t.digest(log),
                   elapsed=round(time.monotonic() - start, 3))
        ledger.append(row)
        with (out / "tests.jsonl").open("a", encoding="utf-8", newline="\n") as fp:
            print(json.dumps(row, sort_keys=True), file=fp)
    result = inspect(build.doc, claims, expected, reader, logs, revision)
    for rec in ledger:
        t.pinned(work / (rec["name"] + ".lean"), rec["source"])
        t.pinned(work / (rec["name"] + ".log"), rec["output"])
    require([json.loads(s) for s in (out / "tests.jsonl").read_text(encoding="utf-8").splitlines()] == ledger,
            "test ledger changed")
    build.recheck()
    t.pinned(out / "statement.log", sha256(b"").hexdigest())
    require((out / "referee.log").read_text(encoding="utf-8") == reader, "changed referee log")
    check_examples((out / "examples.log").read_text(encoding="utf-8"))
    return dict(result, compiled=t.digest(out / "build.jsonl"), objects=t.digest(out / "objects.json"),
                tests=t.digest(out / "tests.jsonl"), referee=t.digest(out / "referee.log"),
                physical=t.digest(out / "examples.log"), compiler=t.digest(out / "compiler.json"))


def main():
    start = time.monotonic()
    parser = argparse.ArgumentParser(description=__doc__, allow_abbrev=False)
    parser.add_argument("--lean", default="lean", help="Lean 4.36.0 binary")
    parser.add_argument("--packages", type=Path, default=FORMAL / ".lake/packages")
    mode = parser.add_mutually_exclusive_group(required=True)
    mode.add_argument("--sources", action="store_true", help="check sources only")
    mode.add_argument("--cache-modules", action="store_true", help="list direct cache targets")
    mode.add_argument("--preflight", action="store_true", help="check compiler and libraries")
    mode.add_argument("--probe", type=Path, help="new directory for import and example checks")
    mode.add_argument("--output", type=Path, help="new directory for a full replay")
    args = parser.parse_args()
    data = inputs()
    doc, modules, claims, code, expected = data
    if args.cache_modules:
        print(" ".join(doc["external"]))
        return
    print(HEADER, flush=True)
    if args.sources:
        return
    packages = args.packages.resolve()
    if args.preflight:
        t.upstream(args.lean, packages, modules)
        print("PASS compiler and libraries")
        return
    path = (args.probe or args.output).resolve()
    require(not path.exists() and not path.is_relative_to(PROBLEM) and not path.is_relative_to(packages),
            "choose a fresh directory outside the paper and library cache")
    if args.probe:
        examples(path, extra.early(t, modules, path, args.lean, packages))
        return
    extra.referee_context({})
    build = t.Build(args.lean, packages, path)
    build.build()
    examples(path, build.env)
    result = audit(build, claims, code, expected)
    require(inputs() == data, "inputs changed during replay")
    t.pinned(FORMAL / "replay.py", DRIVER_HASH)
    receipt = path / "receipt.json"
    t.store(receipt, dict(result, driver=DRIVER_HASH, inputs=MAP_HASH,
                          elapsed=round(time.monotonic() - start, 3)))
    print(FINAL, t.digest(receipt), flush=True)


if __name__ == "__main__":
    main()
