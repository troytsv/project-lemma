"""Replay the complete finite lower-bound reduction and all upper witnesses locally."""
import argparse
from pathlib import Path
import subprocess
import sys
from time import monotonic

ROOT = Path(__file__).resolve().parents[1]

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lean", action="store_true", help="Also run the clean Lean build and publication gate via Lake")
    parser.add_argument("--lean-only", action="store_true", help="Only run the clean Lean build and publication gate via Lake")
    args = parser.parse_args()
    python = [sys.executable, "-B"]
    jobs = [python + [script] for script in (
        "solution/check_replay_guards.py", "verify_checkpoint.py", "checkpoint2/replay.py", "checkpoint3/verify_five_six.py",
        "checkpoint4/two_marks.py", "checkpoint4/audit.py")]
    for marks in ([], ["--d=3"], ["--two-catalogue"]):
        jobs.append(["node", "checkpoint4/check_layers.mjs", "20", "0", "--low-only", *marks])
    jobs.append(python + ["solution/verify_frame.py"])
    if args.lean_only:
        jobs = []
    if args.lean or args.lean_only:
        upstream = ROOT.parent / "001-mills-number-14" / "formal"
        jobs.append(["lake", "--dir", str(upstream), "env", *python, str(ROOT / "formal/rebuild.py")])
    started = monotonic()
    for job in jobs:
        print("RUN", *job, flush=True)
        subprocess.run(job, cwd=ROOT, check=True)
    print(f"PASS {len(jobs)} replay commands in {monotonic()-started:.1f} seconds.", flush=True)

if __name__ == "__main__":
    main()
