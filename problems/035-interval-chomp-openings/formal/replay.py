"""Expand the pinned Lean sources, compile in import order and audit every declaration."""
import argparse
import os
from pathlib import Path
import shutil
import sys
from tempfile import TemporaryDirectory
import time

sys.path.insert(0, str(Path(__file__).resolve().parent))
from proof_inputs import HERE, prepare, require
from proof_build import build, check_report_parser, compiler, verify_build
from proof_audit import audit, select


def replay(args, out):
    start = time.monotonic()
    partial = args.scope == "Fixed"
    if args.check or partial:
        # A partial run must never issue a release receipt.
        os.environ.pop("GITHUB_ACTIONS", None)
    elif os.environ.get("GITHUB_ACTIONS") == "true":
        require(not (Path(os.environ["RUNNER_TEMP"]) / "referee-audit.txt").exists(),
                "existing referee receipt")
    check_report_parser()
    formal, all_pins = prepare(out)
    selected = select(formal, all_pins, partial)
    _, pins, _, claims, primary, entries = selected
    controls = len(primary) + sum(len(e[2]) for e in entries)
    print(f"Scope {args.scope} | {len(pins)} modules | {len(claims)} contracts | "
          f"{controls} alterations", flush=True)
    if args.check:
        print("Input checks passed. No Lean compilation or theorem verification requested.")
        return
    objects = out / "objects"
    objects.mkdir()
    shutil.copyfile(formal / "lean-toolchain", objects / "lean-toolchain")
    cmd = compiler(args.lean, objects, pins)
    restored = None
    if args.ci_part:
        import ci_groups
        parts = ci_groups.partition(pins)
        identity = ci_groups.identity(cmd)
        # The sources are expanded and any parent artifacts are on this
        # filesystem already. Reserve space for the new objects and logs.
        reserve = {"tables": 800, "six": 1700, "join": 6300}[args.ci_part]
        require(ci_groups.resources(out) >= reserve * 10**6, "insufficient scratch space")
        if args.ci_part == "join":
            restored = ci_groups.restore(objects, parts, identity)
        else:
            pins = parts[args.ci_part]
        early = out / "early"
        early.mkdir()
        first = ci_groups.early_inputs(args.ci_part, pins, restored or {})
        print(f"First compilation targets: {', '.join(ci_groups.EARLY[args.ci_part])}", flush=True)
        restored = build(cmd, formal, objects, early, first, args.jobs, restored=restored)
        ci_groups.resources(out)
    hashes = build(cmd, formal, objects, out, pins, args.jobs, restored=restored)
    if args.ci_part:
        ci_groups.resources(out)
        if args.ci_part != "join":
            verify_build(formal, objects, pins, hashes)
            ci_groups.publish(args.ci_part, objects, pins, hashes, identity)
            return
    work = out / "audit"
    work.mkdir()
    rejected = audit(cmd, work, formal, objects, selected)
    verify_build(formal, objects, pins, hashes)
    require(rejected == controls, "incomplete alteration check")
    from referee import record
    label = "Fixed subset only" if partial else "Interval Chomp"
    record(f"PASS {label} | {len(pins)} modules | {len(claims)} contracts | {rejected} rejections")
    print(f"Elapsed {time.monotonic()-start:.1f}s", flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lean", default="lean", help="Lean 4.36.0 executable")
    parser.add_argument("--scope", choices=("All", "Fixed"), default="All",
                        help="Fixed is a partial check of fixed responses only")
    parser.add_argument("--check", action="store_true", help="expand and check all inputs without Lean")
    parser.add_argument("--jobs", type=int, choices=(1, 2, 3), default=1,
                        help="maximum concurrent Lean processes during light compilation")
    parser.add_argument("--output", type=Path, help="new output directory outside formal, kept after the run")
    parser.add_argument("--ci-part", choices=("tables", "six", "join"),
                        help="reserved for the three jobs of the GitHub workflow")
    args = parser.parse_args()
    if args.ci_part and (args.scope != "All" or args.check or not args.output or args.jobs != 2):
        parser.error("CI requires full scope, --jobs 2 and an explicit --output")
    if args.output:
        out = args.output.resolve()
        require(out != HERE and HERE not in out.parents, "place output outside formal")
        out.mkdir(parents=True, exist_ok=False)
        replay(args, out)
    else:
        with TemporaryDirectory(prefix="interval035-") as directory:
            replay(args, Path(directory).resolve())


if __name__ == "__main__":
    main()
