"""Replay the frozen Problem 002 Lean graph with resumable support jobs."""

import argparse
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile


def support_groups(plan, support, imports):
    seen = set()
    groups = {}
    for i, names in enumerate(plan["support"], 1):
        selected = set(names)
        if not selected or len(names) != len(selected) or selected & seen or selected - support.keys():
            raise ValueError(f"invalid support inventory for group {i}")
        for name in names:
            missing = (imports[name] & support.keys()) - (selected | seen)
            if missing:
                raise ValueError(f"support group {i} has forward dependencies for {name}: {sorted(missing)}")
        seen.update(selected)
        groups[f"support-{i}"] = {name: support[name] for name in names}
    if seen != support.keys():
        raise ValueError("support plan does not cover the complete frozen source inventory")
    return groups


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("frozen", type=Path)
    parser.add_argument("revision")
    parser.add_argument("phase", choices=("support", "layout", "gate"))
    parser.add_argument("inputs", type=Path)
    parser.add_argument("output", type=Path)
    parser.add_argument("--number", type=int)
    args = parser.parse_args()
    if (args.phase == "gate") != (args.number is None):
        parser.error("--number is required for support and layout only")

    frozen = args.frozen.resolve()
    head = subprocess.check_output(["git", "-C", str(frozen), "rev-parse", "HEAD"], text=True).strip()
    if head != args.revision:
        raise ValueError(f"wrong source checkout: {head}")
    subprocess.run(["git", "-C", str(frozen), "diff", "--quiet", "HEAD", "--"], check=True)
    sys.path.insert(0, str(frozen / "problems/002-cover-40-12-2/formal"))
    from kernel_build import build, lean_tool, read_imports, scan_sources, stage_orbits
    from kernel_shards import identity, library_env, partition, verify_shard, write_shard
    from rebuild import ORBIT_INDEX, PROBLEM, run_gate

    lean, version = lean_tool("lean")
    print(version, flush=True)
    context = identity(lean, version, args.revision, os.environ)
    plan = json.loads(Path(__file__).with_name("support-plan.json").read_bytes())
    prior = json.loads(Path(__file__).with_name("provider-checkpoints.json").read_bytes())
    if prior["revision"] != args.revision:
        raise ValueError("provider checkpoint source revision differs")
    with tempfile.TemporaryDirectory(prefix="lemma-002-frozen-") as temp:
        generated_root = Path(temp) / "generated"
        generated, manifests = stage_orbits(ORBIT_INDEX, generated_root)
        tracked = scan_sources(PROBLEM)
        support, join = partition(lean, tracked, generated)
        groups = support_groups(plan, support, read_imports(lean, support))
        parent_receipts = {}
        roots = []
        target = f"support-{args.number}" if args.phase == "support" else None
        if target and target not in groups:
            raise ValueError(f"unknown support group: {target}")
        for phase, selected in groups.items():
            if phase == target:
                receipts = build(selected, args.output, lean, version, library_env(os.environ, roots))
                write_shard(args.output, phase, context, receipts, parent_receipts)
                return 0
            directory = args.inputs / f"lean-{phase}"
            provider = prior["artifacts"].get(phase)
            expected_context = dict(context, run=str(provider.get("run", prior["run"]))) if provider else context
            receipt = verify_shard(directory, phase, expected_context, sources=selected, parents=parent_receipts)
            if provider and receipt != provider["receipt_sha256"]:
                raise ValueError(f"{phase}: prior provider receipt hash differs")
            parent_receipts[phase] = receipt
            roots.append(directory.resolve())

        if args.phase == "layout":
            phase = f"case-{args.number}"
            selected = scan_sources(generated_root / f"case{args.number}")
            case_manifests = [path for path in manifests if path.is_relative_to(generated_root / f"case{args.number}")]
            receipts = build(selected, args.output, lean, version, library_env(os.environ, roots),
                             manifests=case_manifests)
            write_shard(args.output, phase, context, receipts, parent_receipts)
            return 0

        for case in range(1, 16):
            phase = f"case-{case}"
            selected = scan_sources(generated_root / f"case{case}")
            directory = args.inputs / f"lean-{phase}"
            verify_shard(directory, phase, context, sources=selected, parents=parent_receipts)
            roots.append(directory.resolve())

        env = library_env(os.environ, roots)
        build(join, args.output, lean, version, env)
        print(f"Joined {len(support)} clean support modules, {len(generated)} layout modules, and {len(join)} gate modules.",
              flush=True)
        return run_gate(lean, args.output, env)


if __name__ == "__main__":
    raise SystemExit(main())
