"""Rebuild every project module, then check independent types and transitive axioms."""
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

formal = Path(__file__).resolve().parent
gate = formal.parents[2] / "tools/skills/project-lemma-publication/scripts/referee_replay.py"
upstream = ("Median", "CutEnergy", "Rectangle", "Problem010")
local = ("Capped", "TailBound", "TailSum", "Problem011", "Lift", "BlockEnvelope",
         "BlockSum", "Upper", "GridVariation", "Pad", "Interval011",
         "EndpointKernel", "ShiftedPhysical", "ShiftedRate", "Shifted011",
         "Autocorrelation", "RankBridge", "ShortfallCell", "ShortfallTables", "ShortfallData",
         "ShortfallMinorant", "ShortfallPSD", "ShortfallRank", "FullShortfall")


def main():
    lean = shutil.which("lean")
    if not lean or "version 4.36.0," not in subprocess.check_output([lean, "--version"], text=True):
        raise SystemExit("Run with lake env under the pinned Lean 4.36.0 toolchain.")
    with tempfile.TemporaryDirectory(prefix="two-row-") as build:
        env = os.environ.copy()
        paths = [str(Path(p).resolve()) for p in env["LEAN_PATH"].split(os.pathsep) if p]
        env["LEAN_PATH"] = os.pathsep.join([build, *paths])
        for folder, modules in [(formal / "upstream010", upstream), (formal, local)]:
            for module in modules:
                subprocess.run([lean, "-j1", "-DwarningAsError=true",
                                "-o", str(Path(build) / (module + ".olean")), module + ".lean"],
                               cwd=folder, env=env, check=True)
                print("PASS", module, flush=True)
        subprocess.run([sys.executable, "-B", str(gate), str(formal / "theorem-contracts.json"),
                        "--", lean, "-j1"], cwd=build, env=env, check=True)


if __name__ == "__main__":
    main()
