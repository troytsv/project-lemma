"""Build Problem 002 Lean sources into an empty directory and run the publication gate."""

import hashlib
import os
import re
import shutil
import subprocess
import sys
import tempfile
from graphlib import TopologicalSorter
from pathlib import Path


FORMAL = Path(__file__).resolve().parent
PROBLEM = FORMAL.parent
REPO = PROBLEM.parents[1]
UPSTREAM = PROBLEM.parent / "001-mills-number-14" / "formal"
IMPORT = re.compile(r"^\s*(?:public\s+)?import\s+(?:all\s+)?([\w.]+)", re.MULTILINE)


def build_order():
    sources = {}
    for source in sorted(PROBLEM.rglob("*.lean")):
        if any(part.startswith(".") for part in source.relative_to(PROBLEM).parts):
            continue
        if source.stem in sources:
            raise ValueError(f"duplicate Lean module stem: {source.relative_to(PROBLEM)}")
        sources[source.stem] = source
    dependencies = {name: sorted(set(IMPORT.findall(source.read_text(encoding="utf-8"))) & sources.keys())
                    for name, source in sources.items()}
    return [sources[name] for name in TopologicalSorter(dependencies).static_order()]


def main():
    pinned = (UPSTREAM / "lean-toolchain").read_text(encoding="utf-8").strip().split(":v")[-1]
    version = subprocess.check_output(["lean", "--version"], encoding="utf-8").strip()
    if not re.match(rf"Lean \(version {re.escape(pinned)}(?:,|\))", version):
        raise ValueError(f"Expected Lean {pinned}. Found {version}")
    print(version, flush=True)
    sources = build_order()
    with tempfile.TemporaryDirectory(prefix="lemma-002-lean-") as temp:
        output = Path(temp) / PROBLEM.name
        output.mkdir()
        inherited = os.environ.get("LEAN_PATH")
        env = dict(os.environ, LEAN_PATH=os.pathsep.join(filter(None, (str(output), inherited))))
        for source in sources:
            shutil.copyfile(source, output / source.name)
        inventory = output / "theorem-contracts.json"
        gate = output / "formal_gate.py"
        shutil.copyfile(FORMAL / inventory.name, inventory)
        shutil.copyfile(REPO / "tools/skills/project-lemma-publication/scripts" / gate.name, gate)
        for input_path in (inventory, gate):
            print(f"INPUT {input_path.name} sha256={hashlib.sha256(input_path.read_bytes()).hexdigest()}",
                  flush=True)
        for source in sources:
            staged = output / source.name
            digest = hashlib.sha256(staged.read_bytes()).hexdigest()
            print(f"BUILD {source.relative_to(PROBLEM).as_posix()} sha256={digest}", flush=True)
            subprocess.run(["lean", "-j1", "-DwarningAsError=true", "-o", staged.with_suffix(".olean").name,
                            staged.name], cwd=output, env=env, check=True)
        print(f"Clean Problem 002 build passed ({len(sources)} modules).", flush=True)
        result = subprocess.run([sys.executable, "-B", str(gate), str(inventory),
                                 "--", "lean", "-j1"], cwd=output, env=env)
        return result.returncode


if __name__ == "__main__":
    try:
        raise SystemExit(main())
    except (ValueError, OSError, subprocess.CalledProcessError) as exc:
        print(f"Problem 002 formal verification failed: {exc}", file=sys.stderr)
        raise SystemExit(1)
