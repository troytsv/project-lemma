"""Build Problem 002 Lean proofs and run the publication gate."""

import argparse
import os
import subprocess
import sys
import tempfile
from pathlib import Path

from kernel_build import build, digest, include_generated, lean_tool, scan_sources, stage_orbits
from kernel_shards import identity, library_env, partition, verify_shard, write_shard


FORMAL = Path(__file__).resolve().parent
PROBLEM = FORMAL.parent
REPO = PROBLEM.parents[1]
ORBIT_INDEX = PROBLEM / "checkpoint4" / "orbit-certificates" / "index.json"


def run_gate(lean, output, env):
    inventory = FORMAL / "theorem-contracts.json"
    gate = REPO / "tools/skills/project-lemma-publication/scripts/formal_gate.py"
    for path in (inventory, gate):
        print(f"INPUT {path.name} sha256={digest(path)}", flush=True)
    return subprocess.run(
        [sys.executable, "-B", str(gate), str(inventory), "--", lean, "-j1"],
        cwd=output, env=library_env(env, (output,)),
    ).returncode


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lean", default="lean")
    parser.add_argument("--workers", type=int, default=1)
    parser.add_argument("--phase", choices=("full", "support", "layout", "gate"), default="full")
    parser.add_argument("--case", type=int, choices=range(1, 16), help="case number for a layout shard")
    parser.add_argument("--output", type=Path, help="destination for a support or layout shard")
    parser.add_argument("--inputs", type=Path, help="directory holding shards from the same workflow run")
    parser.add_argument("--revision", help="exact source revision to bind to shards")
    args = parser.parse_args()
    if (args.phase == "layout") != (args.case is not None):
        parser.error("--case is required only for --phase layout")
    if (args.phase in {"support", "layout"}) != (args.output is not None):
        parser.error("--output is required only for support and layout shards")
    if (args.phase in {"layout", "gate"}) != (args.inputs is not None):
        parser.error("--inputs is required only for layout and gate phases")
    if args.phase != "full" and not args.revision:
        parser.error("--revision is required for shard identity")
    lean, version = lean_tool(args.lean)
    print(version, flush=True)
    tracked = scan_sources(PROBLEM)
    with tempfile.TemporaryDirectory(prefix="lemma-002-lean-") as temp_name:
        temp = Path(temp_name)
        generated_root = temp / "orbit-sources"
        generated, generated_manifests = stage_orbits(ORBIT_INDEX, generated_root, args.case)
        output = args.output.resolve() if args.output else temp / "proofs"
        env = os.environ
        if args.phase == "full":
            sources = include_generated(tracked, generated)
            manifests = sorted(PROBLEM.rglob("manifest.json")) + generated_manifests
            build(sources, output, lean, version, env, workers=args.workers, manifests=manifests)
            print(f"Clean Problem 002 build passed ({len(sources)} modules).", flush=True)
            return run_gate(lean, output, env)
        context = identity(lean, version, args.revision, env)
        if args.phase == "layout":
            upstream = args.inputs.resolve() / "lean-support"
            support_receipt = verify_shard(upstream, "support", context)
            env = library_env(env, (upstream,))
            receipts = build(generated, output, lean, version, env, workers=args.workers,
                             manifests=generated_manifests)
            write_shard(output, f"case-{args.case}", context, receipts, {"support": support_receipt})
            return 0
        support, join = partition(lean, tracked, generated)
        if args.phase == "support":
            receipts = build(support, output, lean, version, env, workers=args.workers)
            write_shard(output, "support", context, receipts, {})
            return 0
        incoming = args.inputs.resolve()
        upstream = incoming / "lean-support"
        support_receipt = verify_shard(upstream, "support", context, sources=support)
        case_dirs = []
        for n in range(1, 16):
            names = scan_sources(generated_root / f"case{n}")
            target = incoming / f"lean-case-{n}"
            verify_shard(target, f"case-{n}", context, sources=names, parents={"support": support_receipt})
            case_dirs.append(target)
        env = library_env(env, (upstream, *case_dirs))
        build(join, output, lean, version, env, workers=args.workers)
        print(f"Joined clean support and all fifteen layout shards ({len(join)} local gate modules).", flush=True)
        return run_gate(lean, output, env)


if __name__ == "__main__":
    try:
        raise SystemExit(main())
    except (KeyError, ValueError, OSError, subprocess.CalledProcessError) as exc:
        print(f"Problem 002 formal verification failed: {exc}", file=sys.stderr)
        raise SystemExit(1)
