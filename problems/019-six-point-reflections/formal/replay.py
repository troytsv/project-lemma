"""Build the complete local Lean closure and verify the publication contracts."""

import argparse
from concurrent.futures import ThreadPoolExecutor
from graphlib import TopologicalSorter
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile
from time import perf_counter


SOURCE = Path(__file__).resolve().parent
IMPORT = re.compile(r"^\s*(?:public\s+)?import\s+([^\r\n]+)", re.MULTILINE)
FORBIDDEN = re.compile(r"\b(?:sorry|sorryAx|admit|axiom|unsafe|native_decide|ofReduceBool|implemented_by|extern)\b")
ROOT_MODULE = "Reflection019"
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
)


def upstream_paths(packages):
    manifest = json.loads((SOURCE / "lake-manifest.json").read_text(encoding="utf-8"))
    paths = []
    for dependency in manifest["packages"]:
        name, revision = dependency["name"], dependency["rev"]
        checkout = packages / name
        actual = subprocess.check_output(
            ["git", "-C", checkout, "rev-parse", "HEAD"], text=True
        ).strip()
        if revision != actual:
            raise ValueError(f"{name}: expected dependency {revision}, obtained {actual}")
        build = checkout / ".lake/build/lib/lean"
        print(f"Upstream {name} {revision} ({'cache present' if build.is_dir() else 'source only'})",
              flush=True)
        if build.is_dir():
            paths.append(str(build))
    return paths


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
        graph.add(module, *dependencies)
        for name in dependencies:
            visit(name)

    visit(ROOT_MODULE)
    if omitted := files.keys() - closure:
        raise ValueError(f"unverified local Lean modules: {', '.join(sorted(omitted))}")
    return graph, files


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


def build_local(lean, env, out, graph, files, workers):
    def build(module):
        start = perf_counter()
        path = files[module]
        obj = out / path.with_suffix(".olean")
        obj.parent.mkdir(parents=True, exist_ok=True)
        subprocess.run([lean, "-j1", "-DwarningAsError=true", "-o", str(obj), str(path)],
                       cwd=SOURCE, env=env, check=True)
        print(f"Built {module} in {perf_counter() - start:.2f}s", flush=True)

    graph.prepare()
    with ThreadPoolExecutor(max_workers=workers) as executor:
        while graph.is_active():
            ready = graph.get_ready()
            try:
                for _ in executor.map(build, ready):
                    pass
            except BaseException:
                executor.shutdown(wait=True, cancel_futures=True)
                raise
            graph.done(*ready)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lean", type=Path, help="pinned executable when Lean is outside PATH")
    parser.add_argument("--packages", type=Path, default=SOURCE / ".lake/packages",
                        help="pinned, checked-out upstream library cache")
    parser.add_argument("--workers", type=int, choices=(1, 2), default=1,
                        help="maximum concurrent module builds, each with Lean -j1")
    args = parser.parse_args()
    lean = str(args.lean.resolve()) if args.lean else shutil.which("lean")
    if not lean:
        parser.error("use Lean 4.36.0 on PATH or pass --lean")
    version = subprocess.check_output([lean, "--version"], text=True).strip()
    if "version 4.36.0," not in version:
        raise ValueError(f"expected Lean 4.36.0, got {version}")
    print(version, flush=True)
    graph, files = source_graph()
    upstream = upstream_paths(args.packages.resolve())
    with tempfile.TemporaryDirectory(prefix="lemma019-lean-") as temp:
        out = Path(temp)
        env = dict(os.environ, LEAN_PATH=os.pathsep.join([str(out), *upstream]))
        build_local(lean, env, out, graph, files, args.workers)
        subprocess.run([lean, "-j1", "-DwarningAsError=true", "Statement.lean"],
                       cwd=SOURCE.parent, env=env, check=True)
        print("Checked the reader-facing Lean statement sheet.", flush=True)
        check_contracts(lean, env, out)
    print(f"Clean kernel build of {len(files)} modules and exact theorem audits passed.", flush=True)


if __name__ == "__main__":
    main()
