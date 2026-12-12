"""Build the complete local Lean closure and verify the publication contracts."""

import argparse
from hashlib import sha256
from graphlib import TopologicalSorter
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile
from contextlib import nullcontext
from time import perf_counter


SOURCE = Path(__file__).resolve().parent
IMPORT = re.compile(r"^\s*(?:public\s+)?import\s+([^\r\n]+)", re.MULTILINE)
FORBIDDEN = re.compile(r"\b(?:sorry|sorryAx|admit|axiom|unsafe|native_decide|ofReduceBool|implemented_by|extern|ofReduceNat|sorryAxTrace|run_tac|set_option\s+debug\.skipKernelTC)\b")
ROOT_MODULE = "Edition019"
REQUIRED = {
    "six-reflection-lower": "Reflection019.six_reflection_lower",
    "six-reflection-equality": "Reflection019.six_reflection_equality",
    "six-reflection-unique": "Reflection019.six_reflection_unique",
    "extremal-shape-physical": "Reflection019.extremalShape_spec",
    "extremal-shapes-distinct-int": "Reflection019.extremalShape_pairwise_int",
    "extremal-shapes-distinct-rat": "Reflection019.extremalShape_pairwise_rat",
    "deletion-coverage": "Reflection019.exists_five_small",
    "five-point-rigidity": "Reflection019.five_rigid",
    "five-catalogue-size-and-distinctness": "Reflection019.fiveCatalogue_length_nodup",
    "five-catalogue-members": "Reflection019.fiveCatalogue_member_spec",
    "five-catalogue-diameter-attainment": "Reflection019.fiveCatalogue_attains_diameter",
    "five-catalogue-reflection-counts": "Reflection019.fiveCatalogue_count_by_reflections",
    "sixth-point-physical-coverage": "Reflection019.Extension.coverage",
    "collision-multiplicity": "Reflection019.Extension.crossing_mass",
}
CONTROLS = (
    ("six-reflection-lower", "26 ≤", "27 ≤"),
    ("six-reflection-equality", "= 26 ↔", "= 25 ↔"),
    ("six-reflection-unique", "∃! i", "∃ i"),
    ("extremal-shape-physical", "7, 9, 12}", "7, 9, 13}"),
    ("deletion-coverage", "≤ 21", "≤ 20"),
    ("five-catalogue-size-and-distinctness", "= 144", "= 145"),
    ("sixth-point-physical-coverage", "= 6 * z", "= 5 * z"),
    ("collision-multiplicity", "length - 26", "length - 25"),
    ("prime-printed-representatives", "3, 21, 26, 36", "3, 21, 26, 35"),
)


TOOLS = SOURCE.parents[2] / "tools/skills/project-lemma-publication/scripts"
COMMIT = "611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9"
AXIOMS = "[propext, Classical.choice, Quot.sound]"


def check(condition, message):
    if not condition:
        raise ValueError(message)


def digest(path):
    return sha256(path.read_bytes()).hexdigest()


def preflight(lean, packages):
    env = os.environ.copy()
    for key in ("LEAN_SYSROOT", "LEAN_PATH", "LEAN_SRC_PATH", "ELAN_TOOLCHAIN"):
        env.pop(key, None)

    def query(exe, flag):
        return subprocess.check_output([str(exe), flag], text=True, env=env, cwd=SOURCE).strip()

    prefix = Path(query(lean, "--print-prefix"))
    lean = str(prefix / "bin" / ("lean.exe" if os.name == "nt" else "lean"))
    version = query(lean, "--version")
    check("version 4.36.0," in version and query(lean, "--githash") == COMMIT, version)
    print(version, flush=True)
    manifest = json.loads((SOURCE / "lake-manifest.json").read_bytes())
    paths = []
    check(len(manifest["packages"]) == 9, "unexpected number of dependencies")
    for dependency in manifest["packages"]:
        name, revision = dependency["name"], dependency["rev"]
        checkout = packages / name
        actual = subprocess.check_output(["git", "-C", checkout, "rev-parse", "HEAD"], text=True).strip()
        check(revision == actual, f"{name}: expected dependency {revision}, obtained {actual}")
        build = checkout / ".lake/build/lib/lean"
        check(build.is_dir() or name == "Cli", f"missing library build for {name}")
        if build.is_dir():
            paths.append(build)
        print(f"Upstream {name} {revision}", flush=True)
    graph, files, external = source_graph()
    for module in sorted(external):
        obj = Path(*module.split(".")).with_suffix(".olean")
        check(any((d / obj).is_file() for d in (prefix / "lib/lean", *paths)),
              f"Missing external import {module}")
    inventory = json.loads((SOURCE / "proof-inputs.json").read_bytes())
    check(inventory["modules"] == {m:digest(SOURCE/f) for m,f in files.items()}, "proof input mismatch")
    for path, want in inventory["checks"].items():
        check(digest(SOURCE.parent/path) == want, f"input mismatch {path}")
    sys.path.insert(0, str(TOOLS))
    from referee_statements import check_statement
    from referee import source_has_sorry
    sheet, imports, claims = check_statement(SOURCE.parent)
    check(imports == [ROOT_MODULE] and inventory["claims"] ==
          {c["id"]:c["theorem"] for c in claims}, "wrong statement inventory")
    for path in (sheet, SOURCE.parent/"checks/Altered.lean", SOURCE.parent/"checks/AlteredContract.lean"):
        text = path.read_text(encoding="utf-8")
        check(not source_has_sorry(text) and not FORBIDDEN.search(text), f"unsupported source {path}")
    order = list(graph.static_order())
    print(f"Preflight passed. {len(order)} proof modules, {len(claims)} contracts.", flush=True)
    return lean, env, paths, order, files, inventory


def source_graph():
    files = {}
    for directory, names, entries in os.walk(SOURCE):
        names[:] = sorted(name for name in names if not name.startswith("."))
        for name in sorted(entry for entry in entries if entry.endswith(".lean")):
            relative = (Path(directory) / name).relative_to(SOURCE)
            files[".".join(relative.with_suffix("").parts)] = relative
    if ROOT_MODULE not in files:
        raise ValueError(f"missing formal entry point {ROOT_MODULE}.lean")
    graph = TopologicalSorter()
    closure = set()
    external = set()

    def visit(module):
        if module in closure:
            return
        closure.add(module)
        path = files[module]
        text = (SOURCE / path).read_text(encoding="utf-8")
        if match := FORBIDDEN.search(text):
            line = text.count("\n", 0, match.start()) + 1
            raise ValueError(f"{path}:{line}: forbidden Lean token {match[0]}")
        imports = [word for raw in IMPORT.findall(text) for word in raw.partition("--")[0].split()]
        dependencies = list(dict.fromkeys(name for name in imports if name in files))
        for dep in set(imports) - set(dependencies):
            check(dep.split(".")[0] in {"Mathlib", "Lean", "Std", "Init"}, f"unexpected import {dep}")
            external.add(dep)
        graph.add(module, *dependencies)
        for name in dependencies:
            visit(name)

    visit(ROOT_MODULE)
    if omitted := files.keys() - closure:
        raise ValueError(f"unverified local Lean modules: {', '.join(sorted(omitted))}")
    return graph, files, external


def check_contracts(lean, env, out):
    gate = SOURCE.parents[2] / "tools/skills/project-lemma-publication/scripts/referee_replay.py"
    inventory = SOURCE / "theorem-contracts.json"

    def command(path):
        return [sys.executable, "-B", str(gate), str(path), "--", lean, "-j1"]

    original = json.loads(inventory.read_text(encoding="utf-8"))
    by_id = {claim["id"]: claim for claim in original["claims"]}
    if original["imports"] != [ROOT_MODULE]:
        raise ValueError(f"contracts must import the checked umbrella module {ROOT_MODULE}")
    for ident, theorem in REQUIRED.items():
        if ident not in by_id or by_id[ident]["theorem"] != theorem:
            raise ValueError(f"required contract absent or renamed: {ident} ({theorem})")
    subprocess.run(command(inventory), cwd=out, env=env, check=True)
    for ident, old, new in CONTROLS:
        claim = by_id[ident]
        if claim["type"].count(old) != 1:
            raise ValueError(f"{ident}: expected exactly one contract alteration site")
        altered = out / f"false-{ident}.json"
        altered.write_text(json.dumps({
            "imports": original["imports"],
            "claims": [dict(claim, type=claim["type"].replace(old, new))],
        }, ensure_ascii=False), encoding="utf-8")
        result = subprocess.run(command(altered), cwd=out, env=env,
                                capture_output=True, encoding="utf-8")
        expected = f"{claim['theorem']} does not have the independently specified proposition"
        if result.returncode != 1 or expected not in result.stdout + result.stderr:
            raise ValueError(f"{ident}: altered contract did not yield the expected type rejection\n"
                             f"{result.stdout}{result.stderr}")
        print(f"Rejected altered {ident} contract.", flush=True)


def run_lean(cmd, cwd, env, output, name, *, rejection=False):
    start = perf_counter()
    times = os.times()
    with subprocess.Popen(cmd, env=env, cwd=cwd, stdout=subprocess.PIPE, stderr=subprocess.STDOUT) as child:
        raw = child.communicate()[0]
        if os.name == "nt":
            import ctypes as ct
            values = [ct.c_uint64() for _ in range(4)]
            ok = ct.windll.kernel32.GetProcessTimes(ct.c_void_p(int(child._handle)), *[ct.byref(v) for v in values])
            check(ok, "GetProcessTimes failed")
            cpu = (values[2].value + values[3].value) / 10**7
        else:
            end = os.times()
            cpu = end.children_user + end.children_system - times.children_user - times.children_system
    (output/(name+".log")).write_bytes(raw)
    text = raw.decode("utf-8-sig").replace("\r\n","\n")
    stat = {"module": name, "exit":child.returncode, "cpu":round(cpu,3),
            "wall":round(perf_counter()-start,3), "sha256_log":sha256(raw).hexdigest()}
    if not rejection and (output/Path(*name.split(".")).with_suffix(".olean")).exists():
        stat["object"] = digest(output/Path(*name.split(".")).with_suffix(".olean"))
    with (output/"progress.jsonl").open("a", encoding="utf-8") as stream:
        print(json.dumps(stat),file=stream)
    print(f"{name}: exit {child.returncode}, CPU {cpu:.3f}s, wall {stat['wall']:.3f}s", flush=True)
    check(child.returncode == int(rejection), f"unexpected exit in {name}\n{text[-3500:]}")
    return text


def extra_controls(command, env, output):
    for name, lines, phrases in (
        ("Altered", [7,10,13], ["47 < q","46 < q","67 < q","66 < q","5 * p","6 * p"]),
        ("AlteredContract", [5,6,7,9], ["uniform 28 21","uniform 27 20","target ℤ 28 21"]),
    ):
        text = run_lean([*command, name+".lean"], SOURCE.parent/"checks", env, output, name, rejection=True)
        errors = re.findall(rf"{name}\.lean:(\d+):\d+: error: Type mismatch", text)
        check(list(map(int, errors)) == lines and text.count("error:") == len(lines)
              and all(s in text for s in phrases), f"wrong negative diagnostics in {name}\n{text}")
    print("Rejected three prime and four deletion alterations at the intended lines.", flush=True)


def build(lean, env, paths, order, files, inventory, out):
    out.mkdir(parents=True, exist_ok=False)
    env["LEAN_PATH"] = os.pathsep.join(map(str,[out,*paths]))
    command = [lean, "-j1", "-DwarningAsError=true"]
    start = perf_counter()
    expected = inventory["reports"]
    for i, module in enumerate(order):
        path = files[module]
        obj = out/path.with_suffix(".olean")
        obj.parent.mkdir(parents=True, exist_ok=True)
        print(f"[{i+1}/{len(files)}]",end=" ",flush=True)
        text = run_lean([*command, "-o", str(obj), str(path)], SOURCE, env, out, module)
        check(obj.is_file(), f"missing output {module}")
        check(digest(SOURCE/path)==inventory["modules"][module], f"input changed {module}")
        if module in expected:
            reports = [line for line in text.splitlines() if line.startswith("'")]
            wanted = [f"'{d}' "+("does not depend on any axioms" if d=="LiteralAudit019.exception_counts"
                      else "depends on axioms: "+AXIOMS) for d in expected[module]]
            check(reports == wanted, f"wrong axiom reports in {module}\n{text}")
    check(sum(map(len,expected.values()))==41 and set(expected)<=files.keys(), "missing exported audits")
    print("All 41 original prime and deletion axiom reports passed.",flush=True)
    run_lean([*command,"Statement.lean"], SOURCE.parent, env, out, "Statement")
    extra_controls(command, env, out)
    check_contracts(lean, env, out)
    check(all(digest(SOURCE/f) == inventory["modules"][m] for m,f in files.items()),"source changed")
    print(f"Clean kernel build of {len(files)} modules and exact theorem audits passed "
          f"in {perf_counter()-start:.2f} seconds.", flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lean", type=Path, help="pinned executable when Lean is outside PATH")
    parser.add_argument("--packages", type=Path, default=SOURCE / ".lake/packages")
    parser.add_argument("--preflight", action="store_true", help="only check inputs and pinned dependencies")
    parser.add_argument("--out",type=Path,help="new output directory for fresh objects and diagnostic files")
    args = parser.parse_args()
    lean = str(args.lean.resolve()) if args.lean else shutil.which("lean")
    if not lean:
        parser.error("use Lean 4.36.0 on PATH or pass --lean")
    inputs = preflight(lean, args.packages.resolve())
    if args.preflight:
        return
    with (nullcontext(args.out.resolve()) if args.out else tempfile.TemporaryDirectory(prefix="proof019-")) as path:
        out = Path(path) if args.out else Path(path)/"build"
        build(*inputs, out)


if __name__ == "__main__":
    main()
