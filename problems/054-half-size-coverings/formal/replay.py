"""Verify the half-size covering proof, dependencies and controls. Adapted from 051."""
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
MAP_HASH = "ab395bceaa717e64d3dc94146c11ee56f2212b5a3ad853e2536dc61c50a3376f"
HEADER = "PASS 12 modules, 14 direct Mathlib imports, 46 contracts and 46 named alterations"
FINAL = "PASS 054 | 12 modules | 46 contracts | 46 alterations | 16 direct rejections"
TESTS = ("ClientExact", "Model", "CompareTypes", "WrongExact", "WrongBudget", "Inventory")
NEGATIVE = ("WrongExact", "WrongBudget")
REQUIRED = (
    ("dyadic", "BinaryCover.dyadic", "CubicCover"),
    ("baseline", "BinaryCover.baseline", "HalfBlocks"),
    ("edits", "BinaryCover.System.shared", "Paper054"),
    ("shared", "BinaryCover.System.dyadicShared", "Paper054"),
    ("near-lower", "BinaryCover.Nearby.lower", "Paper054"),
    ("near-upper", "BinaryCover.construction", "Paper054"),
    ("separate", "BinaryCover.Budget.lower", "RowBudget"),
    ("realize", "BinaryCover.Budget.realize", "Realization"),
    ("realize-dyadic", "BinaryCover.Budget.near", "Realization"),
    ("ordinary", "BinaryCover.Nearby.bound", "Realization"),
    ("example-upper", "BinaryCover.exampleUpper", "CubicCover"),
    ("example-lower", "BinaryCover.exampleLower", "CubicCover"),
    ("example-plan", "BinaryCover.examplePlan", "CubicCover"),
    ("example-charge", "BinaryCover.exampleCharge", "CubicCover"),
    ("local-cover", "BinaryCover.repair", "LocalCovers"),
    ("transfer", "BinaryCover.transfer", "CubicCover"),
    ("disjoint", "BinaryCover.finiteBound", "CubicCover"),
    ("group-choice", "BinaryCover.groupChoice", "CubicCover"),
    ("single-group", "BinaryCover.uniqueGroup", "BinaryGroups"),
    ("exceptions", "BinaryCover.exceptionCount", "BinaryGroups"),
    ("row-size", "BinaryCover.sizeLimit", "BinaryGroups"),
    ("one-omission", "BinaryCover.omitOne", "LocalCovers"),
    ("join", "BinaryCover.join", "LocalCovers"),
    ("inflate", "BinaryCover.inflate", "LocalCovers"),
    ("through", "BinaryCover.through", "RowBudget"),
    ("link", "BinaryCover.link", "HalfBlocks"),
    ("strict-half", "BinaryCover.strictHalf", "HalfBlocks"),
    ("half", "BinaryCover.lower", "HalfBlocks"),
    ("missing", "BinaryCover.missing", "HalfBlocks"),
    ("local-price", "BinaryCover.localCharge", "HalfBlocks"),
    ("moment", "BinaryCover.energy", "HalfMoments"),
    ("price-sum", "BinaryCover.separateLower", "RowBudget"),
    ("free", "BinaryCover.System.free_insert", "RowSpan"),
    ("capture", "BinaryCover.System.capture", "RowSpan"),
    ("wrong-size", "BinaryCover.System.wrong_le", "HullSize"),
    ("hull", "BinaryCover.System.hullBound", "HullSize"),
    ("short-hull", "BinaryCover.System.smallHull", "HullSize"),
    ("advance", "BinaryCover.System.advance", "HullSize"),
    ("balance", "BinaryCover.System.balanced", "RowPairs"),
    ("meeting", "BinaryCover.System.meeting", "RowPairs"),
    ("packing", "BinaryCover.System.packing", "RowPairs"),
    ("prefix", "BinaryCover.System.escapePrefix", "RowPairs"),
    ("retain", "BinaryCover.System.retain", "RowPairs"),
    ("heavy", "BinaryCover.System.heavyPrice", "EditCost"),
    ("energy-share", "BinaryCover.System.strongEnergy", "EditCost"),
    ("actual", "BinaryCover.System.actualCost", "EditCost"),
)
CLIENT = (
    "HalfClient.physical",
    "HalfClient.interval",
    "HalfClient.exampleEdits",
    "HalfClient.twoDirections",
    "HalfClient.smallCap",
    "HalfClient.localRepair",
    "BinaryCover.dyadic",
    "BinaryCover.baseline",
    "BinaryCover.System.shared",
    "BinaryCover.System.dyadicShared",
    "BinaryCover.Nearby.lower",
    "BinaryCover.construction",
    "BinaryCover.Budget.lower",
    "BinaryCover.Budget.realize",
    "BinaryCover.Budget.near",
    "BinaryCover.Nearby.bound",
    "BinaryCover.exampleUpper",
    "BinaryCover.exampleLower",
    "BinaryCover.examplePlan",
    "BinaryCover.exampleCharge",
    "BinaryCover.repair",
)
MODEL = (
    "'CoverModel.literal' depends on axioms: [propext, Classical.choice, Quot.sound]",
    "'CoverModel.literalCover' depends on axioms: [propext, Classical.choice, Quot.sound]",
    "'CoverModel.changed' depends on axioms: [propext, Classical.choice, Quot.sound]",
    "'CoverModel.formula' depends on axioms: [propext, Classical.choice, Quot.sound]",
    "'CoverModel.price' depends on axioms: [propext]",
)
EXAMPLES = [
    "Schonheim gives 16402, including the exact division at 1023",
    "29 omissions on 36 cells have minimum hitting size 14, dropping a triangle edge gives 13",
    "16254 balanced rows and 64 unequal pairs, with 28 large rows at offset one",
    "18174 blocks of size 2048, compared with 22470 in Morello's Theorem 12",
    "Six identical labels need 20 actual blocks, versus 147 with separate row accounting",
    "Separate price 377, at two edits 17 steps suffice and we use 18, shared coefficients 108 and 324 at g=3 and 4",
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
    required = [(name, theorem) for name, theorem, _ in REQUIRED]
    require(actual == required, "incomplete, misdirected or reordered claim inventory")


def inputs():
    doc, modules = t.inventory()
    require(doc == read_checked() and t.SOURCE_MAP == MAP_HASH, "source drift")
    import referee_statements
    _, roots, claims = referee_statements.check_statement(PROBLEM)
    require(roots == ["Paper054"] and roots[0] == doc["order"][-1], "unexpected root")
    check_claims(claims)
    edits = json.loads((FORMAL / "alterations.json").read_bytes(), object_pairs_hook=unique)
    require(edits.keys() == {c["id"] for c in claims}, "missing or extra alteration")
    require(set(doc["test_imports"]) == set(TESTS) - {"CompareTypes"}, "audit program inventory")
    raw = (FORMAL / "audit/rejections.txt").read_text(encoding="utf-8")
    wrong = [f"WrongExact.lean:{line}:2: error: Type mismatch"
             for line in (13, 19, 24, 29, 34, 41, 47, 54)]
    wrong.extend(f"WrongBudget.lean:{line}:2: error: Type mismatch"
                 for line in (15, 25, 32, 40, 46, 51, 58, 68))
    require([line for line in raw.splitlines() if "error:" in line] == wrong
            and raw.count("but is expected to have type") == 16, "wrong application or type diagnostics")
    code, expected = comparisons(claims, edits)
    require(t.import_list(code.decode(), "CompareTypes") == doc["generated_imports"]["CompareTypes"],
            "comparison imports")
    return doc, modules, claims, code, expected


def comparisons(claims, edits):
    # Kernel comparisons supplement the shared referee's elaborator checks.
    source = ["""import Lean
import Paper054
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 4096
namespace CoverComparison
open Lean

def checkCoverType (source target : Name) (yes : Bool) : Elab.Term.TermElabM Unit := do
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
                           f"  checkCoverType {tick}{q} {tick}{name} {str(label == 'MATCH').lower()}",
                           f'  IO.println "{line}"', ""])
            expected.append(line)
    source.extend(["end CoverComparison", ""])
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
        require(axioms == {"propext", "Quot.sound", "Classical.choice"}, f"client axioms for {name}")
    require(tuple(logs["Model"].splitlines()) == MODEL, "incorrect model tests")
    require(logs["CompareTypes"].splitlines() == expected, "missing or wrong kernel comparison")
    rejection = (FORMAL / "audit/rejections.txt").read_text(encoding="utf-8")
    first, second = rejection.split("WrongBudget.lean:15:2:", 1)
    require(logs["WrongExact"] == first and logs["WrongBudget"] == "WrongBudget.lean:15:2:" + second,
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
    owners = {theorem: module for _, theorem, module in REQUIRED}
    routes = evidence.proof_paths(data, claims, owners)
    used = {m for name in evidence.ROOTS for m in labels[name]["owners"]}
    require(used == doc["proof"].keys(), "unused module across the six conclusions")
    must_fail(check_claims, claims[:-1])
    must_fail(evidence.reader, reader.replace("REFEREE_MODULE ", "MISSING ", 1), doc, claims, revision)
    must_fail(evidence.reader, reader.replace("Classical.choice", "sorryAx", 1), doc, claims, revision)
    must_fail(evidence.reader, reader + "extra report\n", doc, claims, revision)
    for name, bad in (("WrongExact", "timeout\n"), ("WrongExact", logs["WrongExact"].split("\n", 1)[1]),
                      ("WrongBudget", ""), ("ClientExact", logs["ClientExact"].split("\n", 1)[1]),
                      ("Model", ""), ("CompareTypes", logs["CompareTypes"].replace("REJECT", "MATCH", 1))):
        must_fail(small_logs, {**logs, name: bad}, expected)
    for name, target in (("construction", "dyadic"), ("Nearby.lower", "System.heavyPrice"),
                         ("exampleUpper", "repair"), ("exampleCharge", "localCharge")):
        name = "BinaryCover." + name
        must_fail(evidence.route, {**data["tags"]["BODY"], name: set()}, name, "BinaryCover." + target)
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
