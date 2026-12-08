"""Build from source into an empty directory and run the repository's contract gate."""
from pathlib import Path
from graphlib import TopologicalSorter
import os
import re
import shutil
import subprocess
import sys
import tempfile


def main():
    source = Path(__file__).resolve().parent
    repo = source.parents[2]
    lean = Path(sys.argv[1]).resolve() if len(sys.argv) > 1 else shutil.which("lean")
    if not lean:
        sys.exit("Pass the Lean 4.36.0 executable as the first argument.")
    version = subprocess.check_output([lean, "--version"], text=True).strip()
    if "version 4.36.0," not in version:
        sys.exit(f"Expected Lean 4.36.0. Found {version}")
    print(version, flush=True)
    with tempfile.TemporaryDirectory(prefix="petersen15-lean-") as out:
        upstream = [str(Path(p).resolve()) for p in os.environ.get("LEAN_PATH", "").split(os.pathsep) if p]
        env = dict(os.environ, LEAN_PATH=os.pathsep.join([out, *upstream]))
        files = {p.stem: p for p in sorted(source.glob("*.lean"))}
        graph = TopologicalSorter()
        for module, path in files.items():
            imports = re.findall(r"^import (\S+)$", path.read_text(encoding="utf-8"), re.MULTILINE)
            graph.add(module, *(name for name in imports if name in files))
        for module in graph.static_order():
            subprocess.run([lean, "-j1", "-DwarningAsError=true", "-o",
                            str(Path(out) / (module + ".olean")), module + ".lean"],
                           check=True, cwd=source, env=env)
            print("Built", module, flush=True)
        gate = repo / "tools/skills/project-lemma-publication/scripts/referee_replay.py"
        subprocess.run([sys.executable, "-B", str(gate), str(source / "theorem-contracts.json"),
                        "--", lean, "-j1"], cwd=out, env=env, check=True)


if __name__ == "__main__":
    main()
