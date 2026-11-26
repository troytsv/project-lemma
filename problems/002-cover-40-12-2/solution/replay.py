"""Replay the complete finite lower-bound reduction and all upper witnesses locally."""
import argparse
from pathlib import Path
import re
import subprocess
import sys
from time import monotonic

ROOT = Path(__file__).resolve().parents[1]

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lean", action="store_true", help="Also run Lean with an already configured mathlib LEAN_PATH")
    parser.add_argument("--lean-only", action="store_true", help="Only run the formal proof modules")
    args = parser.parse_args()
    python = [sys.executable, "-B"]
    jobs = [python + [script] for script in (
        "verify_checkpoint.py", "checkpoint2/replay.py", "checkpoint3/verify_five_six.py",
        "checkpoint4/two_marks.py", "checkpoint4/audit.py")]
    for marks in ([], ["--d=3"], ["--two-catalogue"]):
        jobs.append(["node", "checkpoint4/check_layers.mjs", "20", "0", "--low-only", *marks])
    jobs.append(python + ["solution/verify_frame.py"])
    if args.lean_only:
        jobs = []
    if args.lean or args.lean_only:
        jobs.extend(["lean", "-j1", "-DwarningAsError=true", script] for script in
                    ("formal/Bipartite.lean", "checkpoint4/ForestSlots.lean",
                     "solution/Frame.lean", "solution/Witness.lean", "solution/Family.lean"))
    started = monotonic()
    for job in jobs:
        print("RUN", *job, flush=True)
        if job[0] == "lean":
            result = subprocess.run(job, cwd=ROOT, check=True, capture_output=True, text=True)
            print(result.stdout, end="", flush=True)
            audits = re.findall(r"depends on axioms: \[([^\]]*)\]", result.stdout)
            allowed = {"propext", "Classical.choice", "Quot.sound"}
            if not audits or any(set(names.split(", ")) - allowed for names in audits):
                raise RuntimeError(f"Missing or unexpected axiom report in {job[-1]}")
        else:
            subprocess.run(job, cwd=ROOT, check=True)
    print(f"PASS {len(jobs)} replay commands in {monotonic()-started:.1f} seconds.", flush=True)

if __name__ == "__main__":
    main()
