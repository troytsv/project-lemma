"""Verify Steiner completion and its supporting results. Based on the Paper 048 replay."""
import argparse
from contextlib import chdir, redirect_stderr, redirect_stdout
import os
import re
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
MAP_HASH = "bb66ef1e695c07558cc9c0d2a04597c7b9e2419e48bacd7437ff20123c4eb8e9"
HEADER = "PASS 17 modules, 4 direct Mathlib imports, 54 contracts and 54 named alterations"
FINAL = "PASS 049 | 17 modules | 54 contracts | 54 alterations | 38 direct rejections"
# The first 37 contracts use small-type specializations. The last 17 are concrete.
GENERAL = 37
REQUIRED = (
    ("short-leave", "SimpleLeave.all_widths", "AllWidths"),
    ("short-ranks", "SimpleLeave.extend_through", "SteinerBridge"),
    ("short-packing", "SimpleLeave.steiner_extension", "SteinerBridge"),
    ("leave-pairs", "SimpleLeave.boundary_iff", "PairGlobal"),
    ("packing-pairs", "SimpleLeave.steiner_threshold", "SteinerThreshold"),
    ("packing-path", "SimpleLeave.Threshold.steiner_path", "SteinerThreshold"),
    ("recovery", "SimpleLeave.Solves.recover", "Anchored"),
    ("uniqueness", "SimpleLeave.unique", "Anchored"),
    ("forced", "SimpleLeave.Solves.forced", "Anchored"),
    ("agreement", "SimpleLeave.Pencil.agree", "Gluing"),
    ("saturation", "SimpleLeave.saturated", "Slots"),
    ("enough", "SimpleLeave.enough_candidates", "Slots"),
    ("candidates", "SimpleLeave.solve_candidates", "Gluing"),
    ("inherit", "SimpleLeave.Checks.child", "AllWidths"),
    ("anchored", "SimpleLeave.anchored", "AllWidths"),
    ("gluing", "SimpleLeave.assemble_lists", "Gluing"),
    ("row-count", "SimpleLeave.exact_rows", "Slots"),
    ("restriction", "SimpleLeave.PairGlobal.restrict_split", "PairLink"),
    ("early", "SimpleLeave.no_critical", "AllWidths"),
    ("subtract", "SimpleLeave.subtract_shadow", "PairSingle"),
    ("one-lift", "SimpleLeave.single_lift", "PairSingle"),
    ("one-point", "SimpleLeave.single_descent", "PairSingle"),
    ("all-anchors", "SimpleLeave.boundary_anchored_iff", "PairGlobal"),
    ("pair-labels", "SimpleLeave.PairGlobal.link_iff", "PairGlobal"),
    ("terminal-point", "SimpleLeave.pair_point", "PairEnd"),
    ("terminal-size", "SimpleLeave.pairBlock_card", "PairEnd"),
    ("terminal-width", "SimpleLeave.pairBlock_face", "PairEnd"),
    ("terminal-forced", "SimpleLeave.pairBlock_forced", "PairEnd"),
    ("terminal", "SimpleLeave.pair_end", "PairEnd"),
    ("path", "SimpleLeave.path_iff", "PairPath"),
    ("leave-count", "SimpleLeave.residual_identity", "SteinerBridge"),
    ("added-count", "SimpleLeave.Retains.fresh_size", "SteinerBridge"),
    ("link-count", "SimpleLeave.Retains.link_count", "SteinerBridge"),
    ("trigger", "SimpleLeave.Threshold.trigger", "SteinerThreshold"),
    ("pair-edge", "SimpleLeave.Threshold.edge", "SteinerThreshold"),
    ("determined", "SimpleLeave.Threshold.determined", "SteinerThreshold"),
    ("decision", "SimpleLeave.Threshold.decision", "SteinerThreshold"),
    ("eight-admissible", "SimpleLeave.EightLabels.admissible", "ThresholdCases"),
    ("eight-short", "SimpleLeave.EightLabels.two_missing", "ThresholdCases"),
    ("eight-pass", "SimpleLeave.EightLabels.three_pass", "ThresholdCases"),
    ("eight-fail", "SimpleLeave.EightLabels.three_fail", "ThresholdCases"),
    ("eight-graphs", "SimpleLeave.EightLabels.two_graphs", "PairAnswers"),
    ("eight-answers", "SimpleLeave.EightLabels.two_answers", "PairAnswers"),
    ("meeting", "SimpleLeave.PairEndCases.meeting", "PairEndCases"),
    ("cycle", "SimpleLeave.PairEndCases.cycle_failure", "PairEndCases"),
    ("isolate", "SimpleLeave.PairEndCases.isolate", "PairEndCases"),
    ("floor-at-threshold", "SimpleLeave.ThresholdFloor.floor_trap", "ThresholdCases"),
    ("seven-admissible", "SimpleLeave.SevenLabels.admissible", "SteinerCases"),
    ("seven-short", "SimpleLeave.SevenLabels.one_short", "SteinerCases"),
    ("seven-blocked", "SimpleLeave.SevenLabels.two_short", "SteinerCases"),
    ("floor-below", "SimpleLeave.SevenLabels.floor_failure", "SteinerCases"),
    ("point-failure", "SimpleLeave.FourLabels.point_failure", "SteinerCases"),
    ("plane-admissible", "SimpleLeave.ThirteenLabels.admissible", "SteinerPlane"),
    ("plane", "SimpleLeave.ThirteenLabels.recover_four_set", "SteinerPlane"),
)
CLIENT = {
    "ClientAll": (
        "literal",
        "SimpleLeave.all_widths",
        "SimpleLeave.anchored",
        "SimpleLeave.assemble_lists",
        "SimpleLeave.Solves.recover",
    ),
    "ClientDesign": (
        "extension",
        "SimpleLeave.extend_through",
        "SimpleLeave.steiner_extension",
    ),
    "ClientPair": (
        "two_units",
        "SimpleLeave.boundary_iff",
        "SimpleLeave.boundary_anchored_iff",
        "SimpleLeave.no_critical",
        "SimpleLeave.SevenLabels.one_short",
        "SimpleLeave.SevenLabels.two_short",
        "SimpleLeave.SevenLabels.floor_failure",
        "SimpleLeave.FourLabels.point_failure",
        "SimpleLeave.ThirteenLabels.recover_four_set",
    ),
    "ThresholdClient": (
        "ThresholdClient.criterion",
        "SimpleLeave.steiner_threshold",
        "SimpleLeave.Threshold.decision",
        "SimpleLeave.Threshold.determined",
    ),
    "PairCheck": (
        "SimpleLeave.single_lift",
        "SimpleLeave.single_descent",
        "SimpleLeave.steiner_threshold",
        "PairCheck.keep_link",
        "PairCheck.one_point",
        "PairCheck.old_blocks",
        "PairCheck.Labels.anchored",
        "PairCheck.Labels.attach",
        "PairCheck.Labels.empty_anchor",
        "PairCheck.Labels.skip_failure",
    ),
    "ClientPath": (
        "CheckPath.packing",
        "SimpleLeave.pair_point",
        "SimpleLeave.pairBlock_forced",
        "SimpleLeave.pairBlock_card",
        "SimpleLeave.pairBlock_face",
        "SimpleLeave.pair_end",
        "SimpleLeave.path_iff",
        "SimpleLeave.Threshold.steiner_path",
        "SimpleLeave.EightLabels.two_graphs",
        "SimpleLeave.EightLabels.two_answers",
        "SimpleLeave.PairEndCases.meeting",
        "SimpleLeave.PairEndCases.cycle_failure",
        "SimpleLeave.PairEndCases.isolate",
    ),
}
WITNESS = ("short_lists", "point_budget", "missing_once", "find_block", "split_supported_pair",
           "Threshold.extract", "Threshold.restore")
EXAMPLES = [
    "Old blocks      0167 0257 0347 0356 1256 1346 1357 2345 2367 4567 0246",
    "Missing triples 012 013 014 015 023 045 123 124 127 145 147 247",
    "Graph 0         12 13 14 15 23 45    Completion yes",
    "Old blocks      0167 0257 0347 0356 1256 1346 1357 2345 2367 4567 0124",
    "Missing triples 013 015 023 026 045 046 123 127 145 147 246 247",
    "Graph 0         13 15 23 26 45 46    Completion no",
    "Legal additions with 0246 0123 0145 1247",
    "With 0124, 035 is used by 0356. Vertex 7 has degree zero.",
    "After adding 0123, only 0145 and 1247 remain.",
    "On seven labels 0123 leaves 15 pairs. On thirteen only {0, 1, 3, 9} fits.",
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

TESTS = (*t.CLIENTS, "Model", "CompareTypes", *t.REJECTIONS, "Inventory")

for local_module in (t, evidence, extra):
    require(Path(local_module.__file__).resolve() == FORMAL / (local_module.__name__ + ".py"),
            "unexpected replay module")


def check_claims(claims):
    actual = [(c["id"], c["theorem"]) for c in claims]
    required = [(key, "Paper049.for_" + key.replace("-", "_") if i < GENERAL else q)
                for i, (key, q, _) in enumerate(REQUIRED)]
    require(len(required) == len({q for _, q, _ in REQUIRED}) == 54 and actual == required,
            "incomplete, misdirected or reordered claim inventory")


def diagnostics(name):
    text = (FORMAL / "audit" / (name + ".expected")).read_text(encoding="utf-8")
    pattern = (rf"^{name}\.lean:(\d+):\d+: error: "
               r"(?:Type mismatch|Application type mismatch: The argument)$")
    positions = list(map(int, re.findall(pattern, text, re.M)))
    count = t.REJECTIONS[name]
    require(len(set(positions)) == len(positions) == count == text.count("error:") ==
            text.count("but is expected to have type") == text.count("\nhas type\n") and
            positions == sorted(positions) and text.startswith(name + ".lean:") and
            "timeout" not in text and "warning:" not in text,
            f"invalid expected diagnostics for {name}")
    return text


def inputs():
    doc, modules = t.inventory()
    require(doc == read_checked() and t.SOURCE_MAP == MAP_HASH, "source drift")
    import referee_statements
    _, roots, claims = referee_statements.check_statement(PROBLEM)
    require(roots == ["Paper049"] and roots[0] == doc["order"][-1], "unexpected root")
    check_claims(claims)
    edits = json.loads((FORMAL / "alterations.json").read_bytes(), object_pairs_hook=unique)
    require(edits.keys() == {c["id"] for c in claims}, "missing or extra alteration")
    require(tuple(CLIENT) == t.CLIENTS and sum(map(len, CLIENT.values())) == 44 and
            len(set(TESTS)) == len(TESTS) == 14 and
            set(doc["test_imports"]) == set(TESTS) - {"CompareTypes"}, "audit program inventory")
    require(sum(t.REJECTIONS.values()) == 38, "negative control count")
    for name in t.REJECTIONS:
        diagnostics(name)
    code, expected = comparisons(claims, edits)
    require(t.import_list(code.decode(), "CompareTypes") == doc["generated_imports"]["CompareTypes"],
            "comparison imports")
    return doc, modules, claims, code, expected


def comparisons(claims, edits):
    # The common referee checks closed types. Also compare the original signatures
    # at an arbitrary universe. A kernel error does not count as a type difference.
    source = ["""import Lean
import Paper049
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 4096
namespace PackingComparison
universe u
open Lean

def checkPackingType (source target : Name) (arity : Nat) (yes : Bool) :
    Elab.Term.TermElabM Unit := do
  let .thmInfo c ← getConstInfo source | throwError "expected theorem {source}"
  let .defnInfo d ← getConstInfo target | throwError "expected proposition {target}"
  unless c.levelParams.length == arity && d.levelParams.length == arity do
    throwError "unexpected universes at {source}"
  let prop := mkConst target (c.levelParams.map Level.param)
  let env ← getEnv
  let .ok direct := Kernel.isDefEq env {} c.type prop
    | throwError "kernel error at {source}"
  let .ok reverse := Kernel.isDefEq env {} prop c.type
    | throwError "kernel error in reverse check at {source}"
  unless direct == yes && reverse == yes do throwError "wrong comparison at {source}"
"""]
    expected = []
    tick = chr(96) * 2
    for i, c in enumerate(claims):
        key, q, prop = c["id"], c["theorem"], c["type"]
        before, after = edits[key]
        require(before and before != after and prop.count(before) == 1, f"ambiguous edit {key}")
        versions = [("", q, 0)]
        if i < GENERAL:
            versions.append(("FULL", REQUIRED[i][1], 1))
        for prefix, theorem, arity in versions:
            for label, ty in (("MATCH", prop), ("REJECT", prop.replace(before, after))):
                if arity:
                    require(ty.count("{α : Type}") == 1, f"missing universe for {key}")
                    ty = ty.replace("{α : Type}", "{α : Type u}")
                name = prefix + label + str(i)
                line = f"{prefix}{label} {key} {theorem}"
                source.extend([f"def {name} : Prop := (", *("  " + s for s in ty.splitlines()), ")"])
                if label == "MATCH":
                    level = ".{u}" if arity else ""
                    source.append(f"example : {name}{level} := @{theorem}{level}")
                source.extend(["run_cmd Lean.Elab.Command.liftTermElabM do",
                               f"  checkPackingType {tick}{theorem} {tick}{name} {arity} "
                               + str(label == "MATCH").lower(),
                               f'  IO.println "{line}"', ""])
                expected.append(line)
    require(len(set(expected)) == len(expected) == 182, "missing comparison")
    source.extend(["end PackingComparison", ""])
    return "\n".join(source).encode(), expected


def check_examples(text):
    require(text.splitlines() == EXAMPLES, "unexpected physical example results")


def examples(out, env):
    cmd = [sys.executable, "-I", "-B", "-X", "utf8", PROBLEM / "verification/examples.py"]
    check_examples(t.run(cmd, PROBLEM, env, out / "examples.log"))
    print("PASS examples", len(EXAMPLES), "output lines", flush=True)


def test_source(name, code):
    if name == "CompareTypes":
        return code
    return (FORMAL / "audit" / (name + ".lean.in")).read_bytes()


def small_logs(logs, expected):
    import referee
    for file, names in CLIENT.items():
        text = logs[file]
        reports = referee.parse_axiom_reports(text)
        require(tuple(reports) == names and len(text.splitlines()) == len(names) and
                all(used == evidence.AXIOMS for used in reports.values()), f"client axioms for {file}")
    require(logs["Model"].splitlines() == ["WITNESS " + name for name in WITNESS],
            "wrong private statements")
    require(logs["CompareTypes"].splitlines() == expected, "missing or wrong kernel comparison")
    for name in t.REJECTIONS:
        require(logs[name] == diagnostics(name), f"wrong direct rejection diagnostics for {name}")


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
    routes = evidence.proof_paths(data, claims, REQUIRED)
    require({m for entry in labels.values() for m in entry["owners"]} == doc["proof"].keys(),
            "unused proof module")
    must_fail(check_claims, claims[:-1])
    must_fail(evidence.reader, reader.replace("REFEREE_MODULE ", "MISSING ", 1), doc, claims, revision)
    must_fail(evidence.reader, reader.replace("Classical.choice", "sorryAx", 1), doc, claims, revision)
    must_fail(evidence.reader, reader + "extra report\n", doc, claims, revision)
    changes = [(key, logs[key].split("\n", 1)[1]) for key in (*t.CLIENTS, *t.REJECTIONS)]
    changes.extend([("WrongPath", "timeout\n"), ("Model", ""),
                    ("CompareTypes", logs["CompareTypes"].replace("REJECT", "MATCH", 1)),
                    ("CompareTypes", logs["CompareTypes"].replace("FULLMATCH", "MATCH", 1))])
    for name, bad in changes:
        must_fail(small_logs, {**logs, name: bad}, expected)
    for root, target in (("Paper049.for_packing_path", "SimpleLeave.Threshold.steiner_path"),
                         ("SimpleLeave.Threshold.steiner_path", "SimpleLeave.path_iff"),
                         ("SimpleLeave.Threshold.decision", "SimpleLeave.boundary_iff"),
                         ("SimpleLeave.single_descent", "SimpleLeave.single_lift")):
        must_fail(evidence.route, {**data["tags"]["BODY"], root: set()}, root, target)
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
        rc = int(name in t.REJECTIONS)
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
