"""Build every Problem 020 module and audit its exact contracts from pinned sources."""

import argparse
from contextlib import chdir
from graphlib import TopologicalSorter
import hashlib
import json
import math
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
SCRIPTS = HERE.parents[2] / "tools/skills/project-lemma-publication/scripts"
CONTRACTS = HERE / "theorem-contracts.json"
TOOLCHAIN = "leanprover/lean4:v4.36.0"
LAKE_PINS = {
    "mathlib": "fc4f59e577feb1a4956671bc04ac18aaaf8cd842",
    "plausible": "054b228ce0ac61d767c6e71ba73a24728f191b72",
    "LeanSearchClient": "4fb58e749ef3fc0395fe274f6cab70c2ea85f1c9",
    "importGraph": "8370c640afcd1cc3fb1cb9bf1560cc66eafee5e0",
    "proofwidgets": "2f0f3520daeac2d9310ff25b7a877a0e5cdaa203",
    "aesop": "66ff77cf0c4c898799e4b94d14db55f7a02d0c5a",
    "Qq": "ff055a2fcc835935e0ae607339b455a5f5896b4b",
    "batteries": "b4b25a3886a16daacaf6615c2eea7170a6e8f458",
    "Cli": "50810f72af7618bee62fe9800dc26e806c188703",
}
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
V1_CLAIMS = {
    "physical-two-coset-exclusion": ("Two020.no_two_cosets", "Spec020.exclusion"),
    "sharp-prime-five": ("Two020.exists_two_coset_basis_five", "Spec020.five"),
}
V2_CLAIMS = {
    "one-overlap-exclusion-seven": (
        "OneOverlap020.PhysicalSpecification.excludes_5_10_at_seven", "SpecOneOverlap020.seven"),
    "one-overlap-exclusion-thirteen": (
        "OneOverlap020.PhysicalSpecification.excludes_10_17_at_thirteen", "SpecOneOverlap020.thirteen"),
    "one-overlap-exclusion-thirty-one": (
        "OneOverlap020.PhysicalSpecification.excludes_26_37_at_thirty_one", "SpecOneOverlap020.thirtyOne"),
    "one-overlap-sharp-three": (
        "OneOverlap020.PhysicalSpecification.exists_sharp_one_surplus_at_three", "SpecOneOverlap020.three"),
    "one-overlap-branch-bridge": (
        "OneOverlap020.PhysicalSpecification.excludes_sharp_split_of_checked_branches", "SpecOneOverlap020.branchBridge"),
}
V1_MODULES = {
    "BasisSpan014", "Core020", "Double020", "Five020", "Physical020", "Problem020",
    "Profile020", "Relative", "Rows020", "Single020", "Spec020",
}
PARTS = {f"OneOverlap31Part{number:02d}" for number in range(64)}
COMPLETE = "OneOverlap31Complete"
COMMON = "Table31Common"
IMPORT_HEADER = re.compile(r"^(?:public[ \t]+)?(?:meta[ \t]+)?import\b")
IMPORT_LINE = re.compile(r"(?:public[ \t]+)?(?:meta[ \t]+)?import[ \t]+([\w.']+)[ \t]*(?:--.*)?")
LEAN_FLAGS = ["-j1", "-M4000", "-DwarningAsError=true"]

sys.path.insert(0, str(SCRIPTS))
from referee import audit_modules, check_contract_file, module_sources
from referee_statements import check_statement


def lake_pins():
    entries = json.loads((HERE / "lake-manifest.json").read_bytes())["packages"]
    pinned = {entry["name"]: entry["rev"] for entry in entries}
    if pinned != LAKE_PINS or len(entries) != len(LAKE_PINS):
        raise ValueError("Lake package revisions differ from the recorded v1 pins")
    return pinned


def imports_of(path):
    names = set()
    for line in path.read_text(encoding="utf-8-sig").splitlines():
        line = line.strip()
        if IMPORT_HEADER.match(line):
            match = IMPORT_LINE.fullmatch(line)
            if not match:
                raise ValueError(f"use one import per line in {path.name}: {line}")
            names.add(match[1])
    return names


def source_plan():
    if (HERE / "lean-toolchain").read_text(encoding="utf-8").strip() != TOOLCHAIN:
        raise ValueError(f"expected toolchain {TOOLCHAIN}")
    lake_pins()
    _, contract_imports, registry = check_statement(HERE.parent)
    claims = {claim["id"]: (claim["theorem"], claim["type"]) for claim in registry}
    expected_claims = V1_CLAIMS | V2_CLAIMS
    if claims != expected_claims:
        changed = {ident for ident in claims.keys() | expected_claims.keys()
                   if claims.get(ident) != expected_claims.get(ident)}
        raise ValueError(f"registered exact theorem/type pairs differ: {', '.join(sorted(changed))}")
    if len(contract_imports) != len(set(contract_imports)):
        raise ValueError("contract inventory must not import a module twice")
    if json.loads((UPSTREAM / "pin.json").read_bytes()) != PINS:
        raise ValueError("upstream provenance does not match the recorded release pins")
    for filename, pin in PINS.items():
        digest = hashlib.sha256((HERE / filename).read_bytes()).hexdigest()
        if digest != pin["sha256"]:
            raise ValueError(f"pinned source changed: {filename}")

    files = module_sources(HERE.parent)
    if any(path.parent != HERE for path in files.values()):
        raise ValueError("release Lean modules must use the top-level formal/ directory")
    required = V1_MODULES | PARTS | {COMPLETE, COMMON} | set(contract_imports)
    if missing := required - files.keys():
        raise ValueError(f"missing theorem source: {', '.join(sorted(missing))}")
    if parts := {name for name in files if name.startswith("OneOverlap31Part")} - PARTS:
        raise ValueError(f"unexpected p=31 proof shards: {', '.join(sorted(parts))}")

    order = TopologicalSorter()
    mathlib = set()
    for module, path in files.items():
        imports = imports_of(path)
        if module in PARTS and COMMON not in imports:
            raise ValueError(f"{module} does not import its common p=31 certificate definitions")
        if module == COMPLETE and (imports & PARTS) != PARTS:
            raise ValueError(f"{COMPLETE} must import all 64 p=31 proof shards")
        for name in sorted(imports):
            if name in files or name.split(".")[0] in {"Std", "Lean", "Init"}:
                continue
            if name.split(".")[0] == "Mathlib":
                mathlib.add(name)
            else:
                raise ValueError(f"missing local source for {module}'s import {name}")
        order.add(module, *sorted(imports & files.keys()))
    return [files[name] for name in order.static_order()], sorted(mathlib), len(claims)


def dependency_libraries(package_directory):
    libraries = []
    for name, expected in lake_pins().items():
        checkout = package_directory.resolve() / name
        revision = subprocess.check_output(["git", "-C", checkout, "rev-parse", "HEAD"], text=True).strip()
        if revision != expected:
            raise ValueError(f"revision mismatch for {name}: {revision}")
        libraries.append(str(checkout / ".lake/build/lib/lean"))
    return libraries


def build(args):
    sources, mathlib, claims = source_plan()
    if args.sources_only:
        print(f"Source inventory verified: {len(sources)} modules, {len(PARTS)} p=31 proof shards, "
              f"{len(PINS)} upstream Lean source pins, {len(LAKE_PINS)} Lake packages, {claims} contracts")
        return
    if args.cache_modules:
        print(" ".join(mathlib))
        return

    lean = args.lean or shutil.which("lean")
    version = subprocess.check_output([lean, "--version"], text=True).strip() if lean else ""
    if "version 4.36.0," not in version:
        raise ValueError("Lean 4.36.0 required")
    lean = Path(lean).resolve()
    libraries = dependency_libraries(args.packages)
    linux = sys.platform.startswith("linux")
    if args.cpu_budget_minutes is not None and not linux:
        raise ValueError("--cpu-budget-minutes is supported on Linux only")
    if linux:
        from linux_replay import LinuxReplay, move_pilots_first, record, sha256

        replay = LinuxReplay(args.cpu_budget_minutes)
        if args.cpu_budget_minutes is not None:
            sources = move_pilots_first(sources, imports_of)
        checkout = HERE.parents[2]
        head = subprocess.check_output(["git", "-C", checkout, "rev-parse", "HEAD"], text=True).strip() \
            if (checkout / ".git").exists() else None
        record("inputs", source_sha=head, workflow_sha=os.environ.get("GITHUB_SHA"),
               lean_version=version, lean_toolchain=TOOLCHAIN, lean_binary_sha256=sha256(lean),
               lake_pins=lake_pins(), upstream_pins=PINS, contracts_sha256=sha256(CONTRACTS),
               replay_sha256=sha256(Path(__file__)), linux_helper_sha256=sha256(HERE / "linux_replay.py"))
    with tempfile.TemporaryDirectory(prefix="dihedral-two-cosets-lean-") as temp:
        output = Path(temp)
        env = dict(os.environ, LEAN_PATH=os.pathsep.join([str(output), *libraries]))
        command = [lean, *LEAN_FLAGS]
        for index, source in enumerate(sources, 1):
            start = monotonic()
            print(f"Checking {index}/{len(sources)} {source.stem}", flush=True)
            artifact = output / (source.stem + ".olean")
            if linux:
                replay.admit(sources[index - 1:])
                command, ceiling = replay.command(lean)
                replay.build_module(command, source, artifact, env, ceiling)
            else:
                subprocess.run([*command, "-o", artifact, source.name], cwd=source.parent, env=env, check=True)
            print(f"Built {source.stem} in {monotonic() - start:.2f}s", flush=True)
        if linux:
            replay.admit([])
            command, _ = replay.command(lean)
        subprocess.run([sys.executable, "-B", SCRIPTS / "formal_gate.py", CONTRACTS, "--", *command],
                       cwd=output, env=env, check=True)
        inventory = module_sources(HERE.parent)
        built = {".".join(path.relative_to(output).with_suffix("").parts)
                 for path in output.rglob("*.olean")}
        if built != inventory.keys():
            raise ValueError(f"compiled/source module coverage mismatch: {sorted(built ^ inventory.keys())}")
        with chdir(output):
            if linux:
                replay.admit([], audit_reserve=120)
                command, _ = replay.command(lean)
            audit_modules(inventory, command, build_dir=output, env=env, batch_size=16)
            if linux:
                replay.admit([], audit_reserve=30)
                command, _ = replay.command(lean)
            check_contract_file(HERE.parent, command, env=env)
        if linux:
            replay.admit([], audit_reserve=0)
    print(f"PASS clean Lean replay, all-module referee audit and {claims} registered theorem contracts.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lean", type=Path, help="path to Lean 4.36.0")
    parser.add_argument("--packages", type=Path, default=HERE / ".lake/packages",
                        help="checkouts and compiled cache of the pinned Lake packages")
    parser.add_argument("--cpu-budget-minutes", type=float, metavar="MINUTES",
                        help="measure and bound a Linux clean replay in child CPU minutes")
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--sources-only", action="store_true", help="check inputs without executing Lean")
    mode.add_argument("--cache-modules", action="store_true", help="print modules for lake exe cache get")
    try:
        args = parser.parse_args()
        if args.cpu_budget_minutes is not None and (
            not math.isfinite(args.cpu_budget_minutes) or not args.cpu_budget_minutes > 0
            or args.sources_only or args.cache_modules
        ):
            parser.error("--cpu-budget-minutes must be positive and finite and requires a clean build")
        build(args)
    except (KeyError, OSError, ValueError, subprocess.CalledProcessError) as error:
        parser.exit(1, f"Problem 020 replay blocked: {error}\n")
