"""Run with 'lake env python' in the pinned Problem 001 formal directory."""
import os
import shutil
import subprocess
import sys
import tempfile
import time
from pathlib import Path

formal = Path(__file__).resolve().parent
repo = formal.parents[2]
modules = ('Path', 'CycleBound', 'Remove', 'Endpoint', 'BoardBound', 'B5x11', 'B5x11Check', 'B5x12', 'B5x12Check', 'B5x13', 'B5x13Check', 'B15x9', 'B15x9Check', 'Problem009')


def main():
    lean = shutil.which("lean")
    if not lean:
        raise SystemExit("Run from the pinned Lake environment.")
    version = subprocess.check_output([lean, "--version"], text=True).strip()
    print(version, flush=True)
    if "version 4.36.0," not in version:
        raise SystemExit("Use the pinned Lean 4.36.0 toolchain.")
    with tempfile.TemporaryDirectory(prefix="lemma-009-lean-") as directory:
        env = os.environ.copy()
        upstream = [str(Path(p).resolve()) for p in env["LEAN_PATH"].split(os.pathsep) if p]
        env["LEAN_PATH"] = os.pathsep.join([directory, *upstream])
        for module in modules:
            start = time.monotonic()
            subprocess.run([lean, "-j1", "-DwarningAsError=true", "-o", str(Path(directory) / (module + ".olean")),
                            module + ".lean"], cwd=formal, env=env, check=True)
            print(f"PASS {module} in {time.monotonic() - start:.2f} seconds", flush=True)
        gate = repo / "tools/skills/project-lemma-publication/scripts/referee_replay.py"
        return subprocess.run([sys.executable, "-B", str(gate), str(formal / "theorem-contracts.json"),
                               "--", lean, "-j1"], cwd=directory, env=env).returncode


if __name__ == "__main__":
    sys.exit(main())
