"""Build all Problem 020 modules in an empty directory and audit the two contracts."""

import argparse
from graphlib import TopologicalSorter
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile
from time import monotonic


HERE = Path(__file__).resolve().parent
UPSTREAM = HERE / "upstream"
GATE = HERE.parents[2] / "tools/skills/project-lemma-publication/scripts/referee_replay.py"
CONTRACTS = HERE / "theorem-contracts.json"
STATEMENT = HERE.parent / "Statement.lean"
TOOLCHAIN = "leanprover/lean4:v4.36.0"
MATHLIB = "fc4f59e577feb1a4956671bc04ac18aaaf8cd842"
PINS = {
    "Relative.lean": {
        "tag": "dihedral-difference-bases-v1.0.0",
        "revision": "d8658ab87d5426876d933b09ef80f96ba5881d30",
        "path": "problems/007-dihedral-difference-bases/formal/Relative.lean",
        "sha256": "f7911387f3ce171089dbc8577614219634d60294b32256d61599df6dac4497aa",
    },
    "BasisSpan014.lean": {
        "tag": "dihedral-difference-bases-242-v1.0.0",
        "revision": "a8c22138b7edfc44b1334001a1eb6b889436f33b",
        "path": "problems/014-dihedral-difference-bases-242/formal/BasisSpan014.lean",
        "sha256": "9e51ac41a49e1a476d9c20929117e58ae7b9d8008e96ad027b531023714e1ee3",
    },
}
CLAIMS = {
    "physical-two-coset-exclusion": ("Two020.no_two_cosets", "Spec020.exclusion"),
    "sharp-prime-five": ("Two020.exists_two_coset_basis_five", "Spec020.five"),
}


def source_plan():
    if not all((GATE.parent / name).is_file() for name in (
        "referee_replay.py", "referee.py", "referee_statements.py", "formal_gate.py"
    )):
        raise ValueError("missing repository referee proof audit")
    if not STATEMENT.is_file():
        raise ValueError("missing referee Statement.lean")
    if (HERE / "lean-toolchain").read_text(encoding="utf-8").strip() != TOOLCHAIN:
        raise ValueError(f"expected toolchain {TOOLCHAIN}")
    registry = json.loads(CONTRACTS.read_bytes())
    claims = {claim["id"]: (claim["theorem"], claim["type"]) for claim in registry["claims"]}
    if claims != CLAIMS or len(registry["claims"]) != len(CLAIMS):
        raise ValueError("contract inventory must contain both registered theorem/type pairs")
    if json.loads((UPSTREAM / "pin.json").read_bytes()) != PINS:
        raise ValueError("upstream provenance does not match the recorded release pins")
    for filename, pin in PINS.items():
        digest = hashlib.sha256((HERE / filename).read_bytes()).hexdigest()
        if digest != pin["sha256"]:
            raise ValueError(f"pinned source changed: {filename}")

    files = {}
    for source in sorted(HERE.glob("*.lean")):
        files[source.stem] = source
    if missing := (set(registry["imports"]) | {"Problem020", "Five020", "Spec020"}) - files.keys():
        raise ValueError(f"missing theorem source: {', '.join(sorted(missing))}")

    order = TopologicalSorter()
    mathlib = set()
    for module, path in files.items():
        imports = re.findall(r"^import ([\w.]+)[ \t]*$", path.read_text(encoding="utf-8"), re.MULTILINE)
        for name in imports:
            if name in files or name.split(".")[0] in {"Std", "Lean", "Init"}:
                continue
            if name.startswith("Mathlib."):
                mathlib.add(name)
            else:
                raise ValueError(f"missing local source for {module}'s import {name}")
        order.add(module, *(name for name in imports if name in files))
    return [files[name] for name in order.static_order()], sorted(mathlib)


def dependency_libraries(package_directory):
    packages = json.loads((HERE / "lake-manifest.json").read_bytes())["packages"]
    if {dep["rev"] for dep in packages if dep["name"] == "mathlib"} != {MATHLIB}:
        raise ValueError("the Lake manifest does not pin the expected Mathlib revision")
    libraries = []
    for package in packages:
        checkout = package_directory.resolve() / package["name"]
        revision = subprocess.check_output(["git", "-C", checkout, "rev-parse", "HEAD"], text=True).strip()
        if revision != package["rev"]:
            raise ValueError(f"revision mismatch for {package['name']}: {revision}")
        libraries.append(str(checkout / ".lake/build/lib/lean"))
    return libraries


def build(args):
    sources, mathlib = source_plan()
    if args.sources_only:
        print(f"Source inventory verified: {len(sources)} modules, {len(PINS)} pins, {len(CLAIMS)} contracts")
        return
    if args.cache_modules:
        print(" ".join(mathlib))
        return

    lean = args.lean or shutil.which("lean")
    if not lean or "version 4.36.0," not in subprocess.check_output([lean, "--version"], text=True):
        raise ValueError("Lean 4.36.0 required")
    lean = Path(lean).resolve()
    libraries = dependency_libraries(args.packages)
    with tempfile.TemporaryDirectory(prefix="dihedral-two-cosets-lean-") as temp:
        output = Path(temp)
        env = dict(os.environ, LEAN_PATH=os.pathsep.join([str(output), *libraries]))
        flags = ["-j1", "-M4000", "-DwarningAsError=true"]
        for source in sources:
            start = monotonic()
            print(f"Checking {source.stem}", flush=True)
            subprocess.run([lean, *flags, "-o", output / (source.stem + ".olean"), source.name],
                           cwd=source.parent, env=env, check=True)
            print(f"Built {source.stem} in {monotonic() - start:.2f}s", flush=True)
        subprocess.run([sys.executable, "-B", GATE, CONTRACTS, "--", lean, *flags],
                       cwd=output, env=env, check=True)
    print(f"PASS clean Lean replay, all-module referee audit and {len(CLAIMS)} registered theorem contracts.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lean", type=Path, help="path to Lean 4.36.0")
    parser.add_argument("--packages", type=Path, default=HERE / ".lake/packages",
                        help="checkouts and compiled cache of the pinned Lake packages")
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--sources-only", action="store_true", help="check inputs without executing Lean")
    mode.add_argument("--cache-modules", action="store_true", help="print modules for lake exe cache get")
    try:
        build(parser.parse_args())
    except (KeyError, OSError, ValueError, subprocess.CalledProcessError) as error:
        parser.exit(1, f"Problem 020 replay blocked: {error}\n")
