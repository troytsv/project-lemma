"""Compile the release sources in empty storage, then check all 014 contracts."""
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
import time


HERE = Path(__file__).resolve().parent
VENDOR = HERE / "upstream007"
VENDOR_REV = "d8658ab87d5426876d933b09ef80f96ba5881d30"
UPSTREAM = {"Split", "Tile", "Relative", "Obstruction", "Specification", "Problem007"}
GRID = [f"Grid014Part{i:03}" for i in range(115)]
GATE = HERE.parents[2] / "tools/skills/project-lemma-publication/scripts/referee_replay.py"
CLAIMS = {
    "physical-lower": ("Dihedral014.lower", "Spec014.lower"),
    "physical-upper": ("Dihedral014.upper", "Spec014.upper"),
    "physical-interval": ("Dihedral014.interval", "Spec014.interval"),
    "physical-subgroup-normalization": ("Dihedral014.subgroup_bridge", "Spec014.subgroupBridge"),
    "normalized-grid-exclusion": ("Normalized014.normalized_missing", "Spec014.normalizedFailure"),
    "physical-coset-exclusion": ("Dihedral014.no_coset_basis", "Spec014.subgroupConclusion"),
    "exact-coset-minimum": ("Dihedral014.coset_minimum", "CosetSpec014.minimum"),
    "uniform-physical-progression-span": ("SpanResults014.uniform", "SpanSpec014.Uniform"),
    "asymptotic-physical-progression-span": ("SpanResults014.asymptotic", "SpanSpec014.Asymptotic"),
    "order-242-physical-progression-spans": ("SpanResults014.order242", "SpanSpec014.Order242"),
}


def source_plan():
    registry = json.loads((HERE / "theorem-contracts.json").read_bytes())
    claims = {c["id"]: (c["theorem"], c["type"]) for c in registry["claims"]}
    if claims != CLAIMS or len(registry["claims"]) != len(CLAIMS):
        raise ValueError("the contract inventory must contain all ten registered theorem/type pairs")
    if not GATE.is_file():
        raise ValueError("missing repository publication gate")
    pin = json.loads((VENDOR / "pin.json").read_bytes())
    if pin["revision"] != VENDOR_REV or set(pin["sha256"]) != {m+".lean" for m in UPSTREAM}:
        raise ValueError("Problem 007 pin differs from the six registered modules")
    for name, digest in pin["sha256"].items():
        if hashlib.sha256((VENDOR / name).read_bytes()).hexdigest() != digest:
            raise ValueError(f"pinned Problem 007 module changed: {name}")
    files = {}
    for src in [*sorted(VENDOR.glob("*.lean")), *sorted(HERE.glob("*.lean"))]:
        if src.stem in files:
            raise ValueError(f"duplicate Lean module: {src.stem}")
        files[src.stem] = src
    required = set(GRID) | set(registry["imports"]) | UPSTREAM | {"NormalizedSearch", "GridInterval014"}
    if missing := required - files.keys():
        raise ValueError(f"missing registered Lean source: {', '.join(sorted(missing))}")
    order = TopologicalSorter()
    maths = set()
    for module, path in files.items():
        body = path.read_text(encoding="utf-8")
        imports = re.findall(r"^import ([\w.]+)\s*$", body, flags=re.MULTILINE)
        for name in imports:
            if name in files or name in {"Std", "Lean", "Init"}:
                continue
            if name.startswith("Mathlib."):
                maths.add(name)
                continue
            raise ValueError(f"missing local source for {module}'s import {name}")
        order.add(module, *(name for name in imports if name in files))
    return [files[name] for name in order.static_order()], sorted(maths)


def build(args):
    sources, maths = source_plan()
    if args.sources_only:
        print(f"Source inventory verified: {len(sources)} modules, {len(GRID)} grid batches, {len(CLAIMS)} contracts")
        return
    if args.cache_modules:
        print(" ".join(maths))
        return
    lean = args.lean or shutil.which("lean")
    if not lean or "version 4.36.0," not in subprocess.check_output([lean, "--version"], text=True):
        raise ValueError("Lean 4.36.0 required")
    lean = Path(lean).resolve()
    packages = args.packages.resolve()
    libs = []
    for dep in json.loads((HERE / "lake-manifest.json").read_bytes())["packages"]:
        checkout = packages / dep["name"]
        revision = subprocess.check_output(["git", "-C", checkout, "rev-parse", "HEAD"], text=True).strip()
        if revision != dep["rev"]:
            raise ValueError(f"revision mismatch for {dep['name']}: {revision}")
        libs.append(str(checkout / ".lake/build/lib/lean"))
    with tempfile.TemporaryDirectory(prefix="dihedral242-lean-") as temp:
        out = Path(temp)
        env = dict(os.environ, LEAN_PATH=os.pathsep.join([str(out), *libs]))
        flags = ["-j1", "-M4800", "-DwarningAsError=true"]
        for path in sources:
            start = time.monotonic()
            print(f"Checking {path.stem}", flush=True)
            subprocess.run([lean, *flags, "-o", out / (path.stem+".olean"), path.name],
                           cwd=path.parent, env=env, check=True)
            print(f"Built {path.stem} in {time.monotonic()-start:.2f}s", flush=True)
        subprocess.run([sys.executable, "-B", GATE, HERE / "theorem-contracts.json",
                        "--", lean, *flags], cwd=out, env=env, check=True)
    print(f"PASS clean Lean replay and all {len(CLAIMS)} registered theorem contracts.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lean", type=Path, help="path to Lean 4.36.0")
    parser.add_argument("--packages", type=Path, default=HERE / ".lake/packages",
                        help="checkouts and compiled cache of the pinned Lake packages")
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--sources-only", action="store_true", help="check inputs without executing Lean")
    mode.add_argument("--cache-modules", action="store_true", help="list upstream modules for lake exe cache get")
    try:
        build(parser.parse_args())
    except (OSError, ValueError, subprocess.CalledProcessError) as error:
        parser.exit(1, f"Problem 014 replay blocked: {error}\n")
