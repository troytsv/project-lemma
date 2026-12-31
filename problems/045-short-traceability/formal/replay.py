"""Build and check the short traceability theorems, examples and rejection tests."""
import argparse
from contextlib import chdir, redirect_stderr, redirect_stdout
from hashlib import sha256
import json
import os
from pathlib import Path
import re
import runpy
import shutil
import subprocess
import sys
import tempfile
import traceback
from tempfile import TemporaryDirectory


HERE = Path(__file__).resolve().parent
PROBLEM = HERE.parent
TOOLS = HERE.parents[2] / "tools/skills/project-lemma-publication/scripts"
SCRIPTS = {
    "formal_gate.py": "ef6c22937e37fdad6f5700d79bc4f70e3220b3dc5bff451c7830b6ca07a3bbd6",
    "referee.py": "211902548e0db0c79672f24ace57668815812823f31e9e46ba4597cd83b5c1c7",
    "referee_statements.py": "de0ff7d600e8e20c0fcd4cae8ea63b22f3c3f8fa7a2db6019a3dc8d7f30af2da",
    "referee_replay.py": "f3fb0bdca43889cd64122afd88641ac05a3ef97e1efcf2794e3f2f45fc3dd4e4",
}


def require(ok, message):
    if not ok:
        raise ValueError(message)


def digest(path):
    return sha256(path.read_bytes()).hexdigest()


def fixed_file(path, expected):
    require(path.is_file() and path.resolve() == path and digest(path) == expected,
            f"changed, missing or redirected input: {path}")


def check_scripts():
    for name, pin in SCRIPTS.items():
        fixed_file(TOOLS / name, pin)


check_scripts()
sys.path.insert(0, str(TOOLS))
import formal_gate
import referee
import referee_statements


CONTRACTS = HERE / "theorem-contracts.json"
ROOTS = ["TracePaper", "TraceRows", "TraceFan"]
GRAPH = {
    "TraceWords": ["Init"],
    "TracePrescription": ["TraceWords"],
    "TraceGrowth": ["TraceWords"],
    "TraceSufficient": ["TraceWords"],
    "TraceTwins": ["TracePrescription"],
    "TraceShape": ["TraceTwins", "TraceSufficient", "TraceGrowth"],
    "TraceShapeCases": ["TraceShape"],
    "TraceCounts": ["TraceWords"],
    "TraceMaxima": ["TraceShape", "TraceCounts"],
    "TraceCutoff": ["TraceWords"],
    "TraceFinal": ["TraceMaxima", "TraceCutoff"],
    "TraceBoundary": ["TracePrescription"],
    "TracePhysical": ["TraceShape"],
    "TraceFan": ["TraceSufficient"],
    "TraceTernary": ["TraceSufficient"],
    "TracePaper": ["TraceFinal", "TraceTernary", "TraceShapeCases", "TracePhysical", "TraceBoundary"],
    "TraceRows": ["TracePhysical", "TraceMaxima", "TraceCutoff"],
}
TESTS = {
    "TraceShapeGate": ["TraceShapeCases"],
    "TraceProbe": ["TraceBoundary"],
    "TraceRead": ["TraceFinal"],
    "TraceWrong": ["TraceFinal"],
    "TraceLists": ["TracePaper", "TraceRows", "TraceFan"],
    "Kernel": ["Lean.Replay", "Lean.Util.FoldConsts"],
}
REQUIRED = {
    "first-shape": "ShortTrace.firstShape",
    "first-suff": "ShortTrace.firstSuff",
    "first-marks": "ShortTrace.firstMarks",
    "second-shape": "ShortTrace.secondShape",
    "second-suff": "ShortTrace.secondSuff",
    "second-marks": "ShortTrace.secondMarks",
    "repetition": "ShortTrace.Counts.repeated_of_long",
    "private-hits": "ShortTrace.Paper.private_hits",
    "double": "ShortTrace.Paper.double",
    "retained": "ShortTrace.Counts.count",
    "grouped": "ShortTrace.Counts.attain",
    "first-maximum": "ShortTrace.firstMaximum",
    "second-maximum": "ShortTrace.secondMaximum",
    "no-constant-maximum": "ShortTrace.noConstantMaximum",
    "force-division": "ShortTrace.Sharp.criterion",
    "force-parts": "ShortTrace.Paper.remainder",
    "unary": "ShortTrace.Cutoff.unary",
    "penultimate": "ShortTrace.Sharp.beforeLast",
    "last-exception": "ShortTrace.Sharp.lastException",
    "cutoff": "ShortTrace.Sharp.eventual",
    "error-bound": "ShortTrace.Paper.error_bound",
    "limit": "ShortTrace.Paper.rate",
    "table": "ShortTrace.Boundary.at_five",
    "table-change": "ShortTrace.Boundary.compare",
    "weak-tie": "ShortTrace.ShapeCases.tie",
    "baseline": "ShortTrace.Letters.baseline",
    "changed": "ShortTrace.Letters.changed",
    "fan": "ShortTrace.Letters.injective_success",
    "mixed": "ShortTrace.Letters.injective_failure",
    "nine": "ShortTrace.Rows.at_nine",
    "ten": "ShortTrace.Rows.at_ten",
    "ternary-agreement": "ShortTrace.Ternary.agreement",
    "ternary": "ShortTrace.Ternary.example_at_two",
    "ternary-three": "ShortTrace.Ternary.fails_three",
    "fan-all": "ShortTrace.Fan.all_sizes",
}
REPORTS = {
    "TraceShapeGate": [
        "ShortTrace.firstSuff",
        "ShortTrace.secondSuff",
        "ShortTrace.firstShape",
        "ShortTrace.secondShape",
        "ShortTrace.ShapeCases.positive",
        "ShortTrace.ShapeCases.changed_cells",
        "ShortTrace.ShapeCases.tie",
        "ShortTrace.ShapeCases.by_shape",
        "ShortTrace.ShapeCases.short",
    ],
    "TraceProbe": [
        "ShortTrace.prescribe",
        "ShortTrace.two_exterior",
        "ShortTrace.common_exterior",
        "ShortTrace.Defeat.not_traces",
        "ShortTrace.Boundary.at_five",
        "ShortTrace.Boundary.compare",
    ],
    "TracePhysical": [
        "ShortTrace.Letters.baseline",
        "ShortTrace.Letters.changed",
        "ShortTrace.Letters.injective_failure",
        "ShortTrace.Letters.injective_success",
    ],
    "TraceRead": [
        "ShortTrace.firstMaximum",
        "ShortTrace.secondMaximum",
        "ShortTrace.noConstantMaximum",
        "ShortTrace.Sharp.criterion",
        "ShortTrace.Sharp.lastException",
        "ShortTrace.Sharp.beforeLast",
        "ShortTrace.Sharp.eventual",
        "ShortTrace.Cutoff.unary",
        "Verdict.jump",
    ],
}
DIRECT = {
    17: "firstShape",
    21: "secondShape",
    26: "secondShape",
    31: "firstSuff",
    35: "secondSuff",
    40: "firstMaximum",
    45: "secondMaximum",
    50: "secondMaximum",
    54: "noConstantMaximum",
    59: "Sharp.criterion",
    63: "Sharp.eventual",
    67: "Sharp.beforeLast",
    71: "Sharp.lastException",
}
COMMIT = "611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9"
FLAGS = ["-j1", "-M1230" if os.name == "nt" else "-M2500",
         "-DElab.async=false", "-DwarningAsError=true"]
FORBIDDEN = re.compile(
    r"\b(sorry|admit|axiom|native_decide|native|unsafe|partial|opaque|run_cmd|run_tac|"
    r"extern|implemented_by|skipKernelTC|elab|macro|meta)\b"
)


def unique(pairs):
    data = dict(pairs)
    require(len(pairs) == len(data), "duplicate inventory key")
    return data


def read_json(path):
    return json.loads(path.read_bytes(), object_pairs_hook=unique)


def altered(claims, edits):
    require(edits.keys() == {c["id"] for c in claims}, "alteration inventory differs")
    result = []
    for c in claims:
        pair = edits[c["id"]]
        require(isinstance(pair, list) and len(pair) == 2 and all(isinstance(s, str) for s in pair),
                f"bad alteration for {c['id']}")
        before, after = pair
        require(before and before != after and c["type"].count(before) == 1,
                f"ambiguous alteration for {c['id']}")
        result.append(dict(c, type=c["type"].replace(before, after)))
    return result


def check_source(path, parents, proof):
    text = path.read_text(encoding="utf-8")
    if proof:
        require(not FORBIDDEN.search(text) and not referee.source_has_sorry(text),
                f"unexpected declaration or command in {path.name}")
    require(re.findall(r"^import (.+)$", text, re.M) == parents, f"wrong imports in {path.name}")


def check_inputs():
    check_scripts()
    for module in (formal_gate, referee, referee_statements):
        require(Path(module.__file__).resolve() == TOOLS / (module.__name__+".py"),
                "unexpected referee import")
    pins = read_json(HERE / "sources.json")
    require(set(pins) == {"order", "proof", "imports", "checks", "test_imports"}
            and pins["order"] == list(GRAPH) and pins["imports"] == GRAPH
            and pins["test_imports"] == TESTS, "unexpected source order or imports")
    checks = {"formal/audit/" + m + ".lean.in" for m in TESTS}
    checks.update(("formal/theorem-contracts.json", "formal/alterations.json",
                   "formal/lean-toolchain", "formal/replay.py", "Statement.lean",
                   "verification/examples.py"))
    require(checks == pins["checks"].keys(), "missing or extra checks")
    for k in sorted(checks):
        fixed_file(PROBLEM / k, pins["checks"][k])
    require((HERE / "lean-toolchain").read_bytes() == b"leanprover/lean4:v4.36.0\n",
            "unexpected toolchain pin")
    sources = referee.module_sources(PROBLEM)
    require(GRAPH.keys() == pins["proof"].keys() == sources.keys(), "proof inventory differs")
    require(set(HERE.rglob("*.lean")) == set(sources.values()), "unlisted Lean source")
    require(not any(PROBLEM.rglob("*.olean")), "remove compiled inputs from the source package")
    require({p.name for p in (HERE / "audit").iterdir()} == {m+".lean.in" for m in TESTS},
            "audit inventory differs")
    planned = [*GRAPH, *TESTS, "Statement", "ChangedTypes"]
    require(len(planned) == len({n.casefold() for n in planned}), "overlapping module names")
    seen = {"Init"}
    for name, parents in GRAPH.items():
        path = sources[name]
        require(path == HERE / (name + ".lean") and set(parents) <= seen, f"bad order: {name}")
        fixed_file(path, pins["proof"][name])
        check_source(path, parents, True)
        seen.add(name)
    for name, parents in TESTS.items():
        if name != "Kernel":
            require(set(parents) <= seen, f"unknown test dependency: {name}")
        check_source(HERE / "audit" / (name+".lean.in"), parents, name != "Kernel")
    inventory = read_json(CONTRACTS)
    _, imports, claims = referee_statements.check_statement(PROBLEM)
    require(imports == ROOTS and claims == inventory["claims"]
            and [(c["id"], c["theorem"]) for c in claims] == list(REQUIRED.items()),
            "changed statement inventory")
    changes = altered(claims, read_json(HERE / "alterations.json"))
    return pins, claims, changes, digest(HERE / "sources.json")


def reports(name, text):
    entries = referee.parse_axiom_reports(text)
    expected = REPORTS.get(name, [])
    require(list(entries) == expected and len(text.splitlines()) == len(expected),
            f"unexpected output from {name}:\n{text}")


def run(cmd, out, env, log, expected=0):
    job = subprocess.run(cmd, cwd=out, env=env, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    (out / log).write_bytes(job.stdout)
    text = job.stdout.decode("utf-8").replace("\r\n", "\n")
    require(job.returncode == expected, f"{log}: exit code {job.returncode}\n{text}")
    return text


def build(cmd, out, env, pins, order):
    objects = {}
    for i, name in enumerate(order, 1):
        src = out / f"{name}.lean"
        obj = out / f"{name}.olean"
        shutil.copyfile(HERE / src.name, src)
        require(digest(src) == pins[name], f"changed input {name}")
        require(not obj.exists(), f"existing object {name}")
        text = run([*cmd, "-o", obj.name, src.name], out, env, f"{name}.log")
        reports(name, text)
        require(obj.is_file(), f"missing compiled module {name}")
        objects[name] = digest(obj)
        print(f"Built {i}/{len(order)} {name}", flush=True)
    return objects


def kernel_check(cmd, out, env, pins, claims):
    code = (HERE / "audit/Kernel.lean.in").read_text(encoding="utf-8")
    code = code.replace("$IMPORTS", ", ".join("{module := `" + n + "}" for n in ROOTS))
    code = code.replace("$MODULES", " ".join(sorted(pins)))
    code = code.replace("$ROOTS", " ".join(c["theorem"] for c in claims))
    (out / "Kernel.lean").write_bytes(code.encode())
    text = run([*cmd, "Kernel.lean"], out, env, "kernel.log")
    lines = text.splitlines()
    matches = [re.fullmatch(r"used (\w+) (\d+) of (\d+)", line) for line in lines[:-1]]
    require(len(lines) == len(pins) + 1 and all(matches), f"missing dependency data\n{text}")
    require({m[1] for m in matches} == pins.keys(), "kernel import coverage mismatch")
    require(all(0 < int(m[2]) <= int(m[3]) for m in matches), "unexpected module count")
    summary = re.fullmatch(rf"replayed {len(claims)} roots, {len(pins)} modules, "
                           r"(\d+) constants, (\d+) theorems", lines[-1])
    require(summary and int(summary[1]) >= int(summary[2]) >= len(claims),
            f"kernel replay did not complete\n{text}")
    print(lines[-1], flush=True)
    return {m[1]: int(m[3]) for m in matches}


def altered_types(cmd, out, env, changes):
    # Keep only the definitional comparisons. Syntax errors and timeouts must fail here.
    code = formal_gate.lean_source(ROOTS, changes)
    lines = [line for line in code.splitlines() if not line.startswith(("example ", "#print "))]
    (out / "ChangedTypes.lean").write_bytes(("\n".join(lines) + "\n").encode())
    marks = [i for i, line in enumerate(lines, 1) if line.startswith("run_cmd ")]
    expected = [
        f"ChangedTypes.lean:{i}:0: error: {c['theorem']} does not have the independently specified proposition"
        for i, c in zip(marks, changes, strict=True)
    ]
    text = run([*cmd, "ChangedTypes.lean"], out, env, "alterations.log", expected=1)
    require(text.splitlines() == expected, f"unexpected altered-type results\n{text}")
    print(f"Rejected {len(changes)} altered propositions at the intended comparisons.", flush=True)


def referee_log(cmd, out, env):
    """Run the repository CLI in this serial driver, with Lean still isolated."""
    script = TOOLS / "referee_replay.py"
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
            sys.argv = [str(script), str(CONTRACTS), "--", *map(str, cmd)]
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


def audit(cmd, out, env, pins, claims, changes):
    counts = kernel_check(cmd, out, env, pins, claims)
    statement = run([*cmd, PROBLEM / "Statement.lean"], out, env, "statement.log")
    require(not statement, f"unexpected statement diagnostics\n{statement}")
    gate = referee_log(cmd, out, env)
    print(gate, end="", flush=True)
    expect = [f"PASS module axiom audit | {len(pins)} modules | {sum(counts.values())} kernel declarations",
              f"PASS statement contracts | {len(claims)} exact theorem types"]
    lines = gate.splitlines()
    require([s for s in lines if s.startswith("PASS ")] == expect, "incomplete referee audit")
    require(sorted(s for s in lines if s.startswith("REFEREE_MODULE ")) ==
            sorted(f"REFEREE_MODULE {m} {n}" for m, n in counts.items()), "module count mismatch")
    names = [f"{c['id']} | {target} | axioms: " for i, c in enumerate(claims)
             for target in (c["theorem"], f"LemmaPublicationGateExpected{i}")]
    reports = [s for s in lines if "| axioms: " in s]
    for line, name in zip(reports, names + names, strict=True):
        axioms = line.removeprefix(name)
        require(line.startswith(name) and (axioms == "none" or set(axioms.split(", ")) <= formal_gate.AXIOMS),
                f"bad axiom report: {line}")
    altered_types(cmd, out, env, changes)
    return counts


def reject_assignments(text):
    pattern = r"^TraceWrong\.lean:([0-9]+):2: error: Type mismatch\n  @?(?:ShortTrace\.)?([\w.]+)\nhas type$"
    got = [(int(n), name) for n, name in re.findall(pattern, text, re.M)]
    require(got == list(DIRECT.items()) and text.count("error:") == len(DIRECT)
            and text.count("but is expected to have type") == len(DIRECT)
            and "warning:" not in text and "sorryAx" not in text,
            f"unexpected rejection diagnostics:\n{text}")


def clients(cmd, out, env, pins):
    tests = out / "clients"
    tests.mkdir()
    for name in TESTS:
        if name == "Kernel":
            continue
        key = f"formal/audit/{name}.lean.in"
        src = tests / (name + ".lean")
        shutil.copyfile(PROBLEM / key, src)
        fixed_file(src, pins[key])
        reject = name == "TraceWrong"
        text = run([*cmd, src.name], tests, env, name + ".log", int(reject))
        if reject:
            reject_assignments(text)
        else:
            reports(name, text)
        fixed_file(src, pins[key])
        print(f"Checked {name}", flush=True)


def replay(lean, out, data):
    pins, claims, changes, inventory = data
    # Keep the referee's -B -E -s -X utf8 settings when sharing the interpreter.
    require(sys.flags.dont_write_bytecode and sys.flags.ignore_environment
            and sys.flags.no_user_site and sys.flags.utf8_mode,
            "Run the proof with python3 -I -B -X utf8 replay.py as documented.")
    binary = shutil.which(lean)
    require(binary, "Supply --lean or put Lean 4.36.0 on PATH.")
    binary = Path(binary).absolute()
    require(os.pathsep not in str(out), "a path-list separator occurs in the output path")
    build_dir = out / "build"
    build_dir.mkdir()
    shutil.copyfile(HERE / "lean-toolchain", out / "lean-toolchain")
    env = dict(os.environ, LEAN_PATH=str(build_dir), LEAN_NUM_THREADS="1", PYTHONUTF8="1")
    scratch = out / "scratch"
    scratch.mkdir()
    env.update(TMPDIR=str(scratch), TMP=str(scratch), TEMP=str(scratch))
    env.pop("LEAN_SRC_PATH", None)
    env.pop("LEAN_SYSROOT", None)
    version = run([binary, "--version"], out, env, "version.log").strip()
    require("version 4.36.0," in version and COMMIT in version, f"unexpected Lean: {version}")
    print(version, *FLAGS, flush=True)
    cmd = [binary, *FLAGS]
    objects = build(cmd, build_dir, env, pins["proof"], pins["order"])
    counts = audit(cmd, build_dir, env, pins["proof"], claims, changes)
    clients(cmd, out, env, pins["checks"])
    require(check_inputs() == data, "inputs changed during replay")
    require(set(build_dir.rglob("*.olean")) == {build_dir / (m + ".olean") for m in GRAPH},
            "changed object list")
    for name, before in objects.items():
        fixed_file(build_dir / (name+".olean"), before)
        fixed_file(build_dir / (name+".lean"), pins["proof"][name])
    logs = {p.relative_to(out).as_posix(): digest(p) for p in sorted(out.rglob("*.log"))}
    receipt = dict(version=version, flags=FLAGS, scripts=SCRIPTS, driver=digest(Path(__file__)),
                   sources=inventory, proof=pins["proof"], checks=pins["checks"], objects=objects,
                   contracts=REQUIRED, alterations=len(changes), direct=len(DIRECT),
                   declarations=counts, logs=logs)
    (out / "receipt.json").write_bytes((json.dumps(receipt, indent=2) + "\n").encode())
    print(f"PASS 045 | {len(objects)} modules | {len(claims)} contracts | "
          f"{len(changes)} alterations | {len(DIRECT)} direct rejections")


def main():
    parser = argparse.ArgumentParser(description=__doc__, allow_abbrev=False)
    parser.add_argument("--lean", default="lean", help="Lean 4.36.0 executable")
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--output", type=Path, help="create a new directory outside the paper")
    mode.add_argument("--check", "--sources", action="store_true", help="check inputs without Lean")
    args = parser.parse_args()
    data = check_inputs()
    print(f"Checked {len(GRAPH)} sources and {len(REQUIRED)} contract entries.", flush=True)
    if args.check:
        return
    if args.output:
        out = args.output.resolve()
        require(not out.is_relative_to(PROBLEM), "use a fresh directory outside the paper")
        out.mkdir(parents=True, exist_ok=False)
        replay(args.lean, out, data)
    else:
        with TemporaryDirectory(prefix="trace045-") as directory:
            replay(args.lean, Path(directory).resolve(), data)


if __name__ == "__main__":
    main()
