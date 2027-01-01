"""Verify completion on twenty points. Adapted from the 048 and 051 proof packages."""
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
MAP_HASH = "3928bb155467e7439693fc73a21160788f28e632875e3a0859d838ffa914d830"
HEADER = "PASS 14 modules, 3 direct Mathlib imports, 48 contracts and 48 named alterations"
FINAL = "PASS 052 | 14 modules | 48 contracts | 48 alterations | 3 direct rejections"
TESTS = ("TwentyImports", "ThirtyReport", "TwentyReport", "SharpReport", "Model", "CompareTypes",
         "ThirtyWrong", "TwentyWrong", "SharpWrong", "Inventory")
NEGATIVE = {
    "ThirtyWrong": (30, "39", "38"),
    "TwentyWrong": (32, "false", "true"),
    "SharpWrong": (30, "38", "39"),
}
REQUIRED = (
    ("recover", "ReadShort.actual_row", "ThirtyClient"),
    ("one-row", "ReadShort.unique_row", "ThirtyClient"),
    ("one-family", "ReadShort.result", "ThirtyClient"),
    ("maximal", "ReadSharp.result", "SharpClient"),
    ("no-maximal", "ReadSharp.next_size", "SharpClient"),
    ("bound", "ReadTwenty.bound", "TwentyClient"),
    ("even", "ReadTwenty.meetings", "TwentyClient"),
    ("inequivalent", "ReadTwenty.counterexample", "TwentyClient"),
    ("plain", "ReadTwenty.plain", "TwentyClient"),
    ("mixed", "ReadTwenty.mixed", "TwentyClient"),
    ("witnesses", "ReadTwenty.parity", "TwentyClient"),
    ("no-renaming", "ReadTwenty.no_renaming", "TwentyClient"),
    ("verdict", "ReadTwenty.result", "TwentyClient"),
    ("common-limit", "ReadAgreement.limit", "SharpClient"),
    ("common-pair", "ReadAgreement.example_pair", "SharpClient"),
    ("joint", "ReadSharp.both", "SharpClient"),
    ("link", "Twenty.link", "TwentyCap"),
    ("pair-bound", "Twenty.pair_bound", "TwentyCap"),
    ("short-link", "Twenty.short_link", "TwentyDeficit"),
    ("deletion", "Twenty.deletion_bound", "TwentyDeficit"),
    ("range", "Twenty.degree_range", "TwentyDeficit"),
    ("low-card", "Twenty.deficient_card", "TwentyDeficit"),
    ("full-card", "Twenty.full_filter_card", "TwentyDeficit"),
    ("star", "Twenty.star_full", "TwentyStars"),
    ("low-high", "Twenty.low_highs", "TwentyStars"),
    ("common", "Twenty.common_group", "TwentyCore"),
    ("avoid", "Twenty.avoid_quartet", "TwentyResidual"),
    ("fit", "Twenty.missing_fits", "TwentyFit"),
    ("only-addition", "Twenty.only_addition", "TwentyDeficit"),
    ("iff", "Twenty.unique_extension_iff", "TwentyDeficit"),
    ("near", "Twenty.near_of_packing", "TwentyAll"),
    ("insert", "Twenty.fortieth", "TwentyAll"),
    ("unique-extend", "Twenty.just_one", "TwentyAll"),
    ("unique-complete", "Twenty.unique_forty", "TwentyAll"),
    ("optimum", "Twenty.upper", "TwentyCap"),
    ("even-meet", "Twenty.even_meet", "TwentyCap"),
    ("full-degree", "Twenty.opt_degree", "SharpClient"),
    ("common-lower", "Twenty.common_lower", "TwentyData"),
    ("common-bound", "Twenty.common_bound", "SharpClient"),
    ("agreement", "Twenty.agreement", "SharpClient"),
    ("separate", "Twenty.separate", "TwentyOdd"),
    ("plain-opt", "Twenty.plain_opt", "TwentyData"),
    ("mixed-opt", "Twenty.mixed_opt", "TwentyData"),
    ("test", "Twenty.plain_test", "TwentyData"),
    ("mixed-sum", "Twenty.mixed_sum", "TwentyData"),
    ("blocked-size", "Twenty.blocked_size", "TwentyData"),
    ("blocked-packing", "Twenty.blocked_packing", "TwentyData"),
    ("blocked-last", "Twenty.blocked_last", "TwentyData"),
)
REPORTS = {
    "TwentyImports": (
        "Finset.sum_le_sum", "Finset.sum_comm", "Finset.sum_eq_sum_iff_of_le",
        "Finset.card_eq_sum_ones", "Finset.card_le_card_sdiff_add_card", "Finset.image_inter",
        "List.Nodup.card_eq_countP", "Fintype.card_fin", "Equiv.self_comp_symm",
    ),
    "ThirtyReport": (
        "Twenty.upper", "Twenty.deletion_bound", "Twenty.degree_range", "Twenty.deficient_card",
        "Twenty.full_filter_card", "Twenty.star_full", "Twenty.low_highs", "Twenty.common_group",
        "Twenty.avoid_quartet", "Twenty.missing_fits", "Twenty.unique_extension_iff",
        "Twenty.near_of_packing", "Twenty.just_one", "Twenty.fortieth", "Twenty.unique_forty",
        "ReadShort.result", "ReadShort.unique_row", "ReadShort.actual_row",
    ),
    "TwentyReport": (
        "Twenty.upper", "Twenty.even_meet", "Twenty.separate", "Twenty.plain_opt", "Twenty.mixed_opt",
        "Twenty.plain_test", "Twenty.mixed_sum", "ReadTwenty.bound", "ReadTwenty.meetings",
        "ReadTwenty.mixed", "ReadTwenty.plain", "ReadTwenty.parity", "ReadTwenty.no_renaming",
        "ReadTwenty.counterexample", "ReadTwenty.result",
    ),
    "SharpReport": (
        "Twenty.blocked_size", "Twenty.blocked_packing", "Twenty.blocked_last",
        "ReadSharp.result", "ReadSharp.next_size", "ReadSharp.both", "Twenty.opt_degree",
        "Twenty.common_lower", "Twenty.common_bound", "Twenty.agreement",
        "ReadAgreement.limit", "ReadAgreement.example_pair",
    ),
    "Model": ("Twenty.link", "Twenty.pair_bound", "Twenty.short_link", "Twenty.only_addition"),
}
EXAMPLES = [
    "40 blocks in each packing with 36 in common",
    "38 blocked. Points 13 to 20 are full. Blocks 000 and 111 allow only 2 + 2 = 4.",
    "38 extendible. Restore 010 and then 100 on groups 1, 2, 3.",
    "39 blocks. Points of degree eleven 3 4 5 6 9 10",
    "001 to 000 clashes with 010 on 1 2 9 10",
    "111 to 000 clashes with 100 on 5 6 9 10",
    "Plain. Every block meets these points evenly 1 5 9 13 17",
    "Mixed. Point counts in the six blocks 1 5 3 3 3 1 1 1 3 1 1 1 3 1 1 1 3 1 1 1",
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
    require(actual == required and len(actual) == 48, "incomplete, misdirected or reordered claim inventory")


def rejection(name):
    column, supplied, expected = NEGATIVE[name]
    return (f"{name}.lean:4:{column}: error: Type mismatch\n  result\nhas type\n"
            f"  Verdict {supplied}\nbut is expected to have type\n  Verdict {expected}\n")


def inputs():
    doc, modules = t.inventory()
    require(doc == read_checked() and t.SOURCE_MAP == MAP_HASH, "source drift")
    import referee_statements
    _, roots, claims = referee_statements.check_statement(PROBLEM)
    require(roots == ["SharpClient"] and roots[0] == doc["order"][-1], "unexpected root")
    exact = json.loads((FORMAL / "theorem-contracts.json").read_bytes(), object_pairs_hook=unique)
    require(exact == {"imports": roots, "claims": claims}, "inconsistent theorem inventory")
    check_claims(claims)
    edits = json.loads((FORMAL / "alterations.json").read_bytes(), object_pairs_hook=unique)
    require(edits.keys() == {c["id"] for c in claims}, "missing or extra alteration")
    require(set(doc["test_imports"]) == set(TESTS) - {"CompareTypes"}, "audit program inventory")
    raw = (FORMAL / "audit/rejections.txt").read_text(encoding="utf-8")
    require(raw == "".join(rejection(name) for name in NEGATIVE), "wrong rejection fixture")
    require(sha256(("\n".join(EXAMPLES) + "\n").encode()).hexdigest() ==
            "0c76c85a82eadad0b6c0826c206de7fbe881ea8a090cbc0025611227e118d880",
            "wrong example fixture")
    for test, names in REPORTS.items():
        lines = (FORMAL / "audit" / (test + ".lean.in")).read_text(encoding="utf-8").splitlines()
        require(lines[-len(names):] == [f"#print axioms {q}" for q in names],
                f"wrong axiom requests for {test}")
    code, expected = comparisons(claims, edits)
    require(t.import_list(code.decode(), "CompareTypes") == doc["generated_imports"]["CompareTypes"],
            "comparison imports")
    return doc, modules, claims, code, expected


def comparisons(claims, edits):
    # Kernel comparisons supplement the shared referee's elaborator checks.
    source = ["""import Lean
import SharpClient
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 4096
namespace TwentyComparison
open Lean

def checkPackingType (source target : Name) (yes : Bool) : Elab.Term.TermElabM Unit := do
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
        pair = edits[key]
        require(type(pair) is list and len(pair) == 2 and all(type(s) is str for s in pair),
                f"bad edit {key}")
        before, after = pair
        require(before and before != after and prop.count(before) == 1, f"ambiguous edit {key}")
        for label, ty in (("MATCH", prop), ("REJECT", prop.replace(before, after))):
            name = label + str(i)
            line = f"{label} {key} {q}"
            source.extend([f"def {name} : Prop := (", *("  " + s for s in ty.splitlines()), ")"])
            if label == "MATCH":
                source.append(f"example : {name} := @{q}")
            tick = chr(96) * 2
            source.extend(["run_cmd Lean.Elab.Command.liftTermElabM do",
                           f"  checkPackingType {tick}{q} {tick}{name} {str(label == 'MATCH').lower()}",
                           f'  IO.println "{line}"', ""])
            expected.append(line)
    source.extend(["end TwentyComparison", ""])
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


def small_logs(logs, expected, reports):
    """Keep the two requests for Twenty.upper in their original, separate streams."""
    import referee
    local = []
    for name, targets in REPORTS.items():
        raw = logs[name]
        actual = referee.parse_axiom_reports(raw)
        require(tuple(actual) == targets and len(raw.splitlines()) == len(targets),
                f"wrong axiom report order or coverage for {name}")
        for q, axioms in actual.items():
            if name != "TwentyImports":
                local.append(q)
                require(reports.get(q) == sorted(axioms), f"axioms differ from referee for {q}")
            if name == "Model":
                continue  # The four additional reports also have a dependency check.
            wanted = evidence.AXIOMS
            if q == "Finset.card_eq_sum_ones":
                wanted = {"propext", "Quot.sound"}
            if q == "Equiv.self_comp_symm":
                wanted = {"Quot.sound"}
            require(axioms == wanted, f"unexpected axioms for {q}")
    require(sorted(local) == sorted([q for _, q, _ in REQUIRED] + ["Twenty.upper"]),
            "named reports do not cover every contract")
    require(logs["CompareTypes"] == "\n".join(expected) + "\n", "missing or wrong kernel comparison")
    for name in NEGATIVE:
        require(logs[name] == rejection(name), f"wrong type mismatch in {name}")


def must_fail(test, *args):
    try:
        test(*args)
    except ValueError:
        return
    raise ValueError("accepted damaged evidence")


def inspect(doc, claims, expected, reader, logs, revision):
    require(set(logs) == set(TESTS), "missing test log")
    counts, reports = evidence.reader(reader, doc, claims, revision)
    small_logs(logs, expected, reports)
    data = evidence.walk(logs["Inventory"], doc, counts)
    labels = evidence.attest(data, claims, reports)
    owners = {theorem: module for _, theorem, module in REQUIRED}
    routes = evidence.proof_paths(data, claims, owners)
    used = {m for name in evidence.ROOTS for m in labels[name]["owners"]}
    require(used == doc["proof"].keys(), "unused proof module")
    require(set(labels["ReadShort.result"]["owners"]) == t.reach(doc["imports"], ["ThirtyClient"]),
            "the ordinary completion theorem must use the structural branch alone")

    # Reject incomplete contracts, reassigned declarations, altered diagnostics,
    # and paths that survive only as references in types.
    # Bit 20 is outside Fin 20. Even a mask edit invisible on the board must fail.
    data_source = (FORMAL / "TwentyData.lean").read_bytes()
    t.check_bytes(data_source, doc["proof"]["TwentyData"], "TwentyData")
    must_fail(t.check_bytes, data_source.replace(b"0x00333", b"0x100333", 1),
              doc["proof"]["TwentyData"], "TwentyData")
    must_fail(check_claims, claims[:-1])
    must_fail(evidence.proof_paths, data, claims, {**owners, "Twenty.common_bound": "TwentyData"})
    must_fail(evidence.reader, reader.replace("REFEREE_MODULE ", "MISSING ", 1), doc, claims, revision)
    must_fail(evidence.reader, reader.replace("Classical.choice", "sorryAx", 1), doc, claims, revision)
    must_fail(evidence.reader, reader + "extra report\n", doc, claims, revision)
    must_fail(evidence.reader, "\n".join(reader.splitlines()[:-1]) + "\n", doc, claims, revision)
    for name in NEGATIVE:
        for bad in ("", "timeout\n", logs[name].partition("\n")[2]):
            must_fail(small_logs, {**logs, name: bad}, expected, reports)
    for name in REPORTS:
        must_fail(small_logs, {**logs, name: logs[name].partition("\n")[2]}, expected, reports)
    repeated = logs["ThirtyReport"].splitlines()[0] + "\n" + logs["ThirtyReport"]
    must_fail(small_logs, {**logs, "ThirtyReport": repeated}, expected, reports)
    bad = logs["CompareTypes"].replace("REJECT common-limit ", "MATCH common-limit ", 1)
    must_fail(small_logs, {**logs, "CompareTypes": bad}, expected, reports)
    must_fail(check_examples, "\n".join(EXAMPLES).replace("36 in common", "35 in common") + "\n")
    must_fail(check_examples, "\n".join(EXAMPLES).replace("38 extendible", "37 extendible") + "\n")
    for name, target in (("ReadSharp.result", "Twenty.blocked_last"),
                         ("Twenty.missing_fits", evidence.private_name(data, "TwentyFit", "count_twice")),
                         ("ReadTwenty.no_renaming", "Twenty.separate"),
                         ("Twenty.common_bound", evidence.private_name(data, "SharpClient", "one_loss"))):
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
    last = build.steps[-1]
    old = last["deps"]["TwentyClient"]
    changed = ("1" if old[0] == "0" else "0") + old[1:]
    damaged = dict(last, deps={**last["deps"], "TwentyClient": changed})
    must_fail(t.build_graph, build.doc, [*build.steps[:-1], damaged], build.objects)
    must_fail(t.build_graph, build.doc, build.steps, {**build.objects, "Old.olean": old})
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
