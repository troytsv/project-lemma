"""Build exactly the publication contract closure and check physical theorem types."""

import argparse
from graphlib import TopologicalSorter
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile
import time

SOURCE = Path(__file__).resolve().parent
INVENTORY = SOURCE / "theorem-contracts.json"
IMPORT = re.compile(r"^(?:public )?import ([\w.]+)\s*$", re.MULTILINE)
FORBIDDEN = re.compile(r"\b(?:sorry|admit|axiom|unsafe|native_decide|ofReduceBool)\b")


def closure(inventory):
    local = {
        ".".join(path.relative_to(SOURCE).with_suffix("").parts): path
        for path in SOURCE.rglob("*.lean")
        if ".lake" not in path.relative_to(SOURCE).parts
    }
    graph = TopologicalSorter()
    visited = set()
    upstream = set()

    def visit(name):
        if name in visited:
            return
        if name not in local:
            raise ValueError(f"missing local module {name}")
        visited.add(name)
        raw = local[name].read_text(encoding="utf-8")
        match = FORBIDDEN.search(raw)
        if match:
            number = raw.count("\n", 0, match.start()) + 1
            raise ValueError(f"{local[name]}:{number}: forbidden proof token {match[0]}")
        dependencies = []
        for module in IMPORT.findall(raw):
            if module.startswith("Mathlib."):
                upstream.add(module)
            elif module.partition(".")[0] not in {"Init", "Lean", "Std"}:
                dependencies.append(module)
        graph.add(name, *dependencies)
        for dependency in dependencies:
            visit(dependency)

    for module in inventory["imports"]:
        visit(module)
    if set(local) != visited:
        raise ValueError(f"Lean files outside contract closure: {sorted(set(local) - visited)}")
    return local, graph, upstream


def check_contracts(lean, environment, out, inventory):
    environment = dict(environment, PYTHONIOENCODING="utf-8")
    gate = SOURCE.parents[2] / "tools/skills/project-lemma-publication/scripts/referee_replay.py"

    def command(source):
        return [sys.executable, "-B", str(gate), str(source), "--", lean, "-j1"]

    subprocess.run(command(INVENTORY), cwd=out, env=environment, check=True)
    controls = json.loads((SOURCE / "negative-controls.json").read_text(encoding="utf-8"))
    for ident, before, after in controls:
        claim = next(claim for claim in inventory["claims"] if claim["id"] == ident)
        if claim["type"].count(before) != 1:
            raise ValueError(f"mutation for {ident} must match precisely once")
        changed = dict(claim, type=claim["type"].replace(before, after))
        wrong = dict(imports=inventory["imports"], claims=[changed])
        candidate = out / f"wrong-{ident}.json"
        candidate.write_text(json.dumps(wrong, ensure_ascii=False), encoding="utf-8")
        result = subprocess.run(command(candidate), cwd=out, env=environment,
                                capture_output=True, encoding="utf-8", check=False)
        expected = f"{claim['theorem']} does not have the independently specified proposition"
        if result.returncode != 1 or expected not in result.stdout + result.stderr:
            raise ValueError(f"wrong contract {ident} did not yield exact type rejection\n"
                             f"{result.stdout}{result.stderr}")
        print(f"Rejected altered {ident} contract.", flush=True)
    return len(controls)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lean", help="path to the pinned Lean executable")
    parser.add_argument("--upstream-imports", action="store_true")
    args = parser.parse_args()
    inventory = json.loads(INVENTORY.read_text(encoding="utf-8"))
    local, graph, upstream = closure(inventory)
    if args.upstream_imports:
        print(*sorted(upstream), sep="\n")
        return
    lean = str(Path(args.lean).resolve()) if args.lean else shutil.which("lean")
    if not lean:
        raise ValueError("run from lake env or pass the Lean 4.36.0 executable")
    version = subprocess.check_output([lean, "--version"], encoding="utf-8").strip()
    if "version 4.36.0," not in version:
        raise ValueError(f"Expected Lean 4.36.0. Found {version}")
    print(version, flush=True)
    sources = [str(Path(p).resolve()) for p in os.environ.get("LEAN_PATH", "").split(os.pathsep) if p]
    with tempfile.TemporaryDirectory(prefix="affine13-lean-") as temporary:
        output = Path(temporary)
        env = dict(os.environ, LEAN_PATH=os.pathsep.join([str(output), *sources]))
        for module in graph.static_order():
            path = local[module].relative_to(SOURCE)
            object_path = output / path.with_suffix(".olean")
            object_path.parent.mkdir(exist_ok=True, parents=True)
            start = time.monotonic()
            subprocess.run([lean, "-j1", "-DwarningAsError=true", "-o",
                            str(object_path), str(path)], cwd=SOURCE, env=env, check=True)
            print(f"Built {module} in {time.monotonic() - start:.3f} s", flush=True)
        controls = check_contracts(lean, env, output, inventory)
    print(json.dumps({"modules": len(local), "contracts": len(inventory["claims"]),
                      "rejected": controls}), flush=True)


if __name__ == "__main__":
    main()
