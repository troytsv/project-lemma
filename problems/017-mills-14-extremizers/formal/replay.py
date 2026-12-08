"""Rebuild the classification and check its exact theorem contract and axioms."""

from graphlib import TopologicalSorter
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile


SOURCE = Path(__file__).resolve().parent
IMPORT = re.compile(r"^(?:public )?import ([\w.]+)\s*$", re.MULTILINE)
FORBIDDEN = re.compile(r"\b(?:sorry|admit|axiom|unsafe|native_decide|ofReduceBool)\b")


def sources():
    provenance = json.loads((SOURCE / "Verification/l14-provenance.json").read_text(encoding="utf-8"))
    for name, hashes in provenance["files"].items():
        raw = (SOURCE / "L14" / name).read_bytes().replace(b"\r\n", b"\n")
        if hashlib.sha256(raw).hexdigest() != hashes["lean436Sha256"]:
            raise ValueError(f"vendored Problem 001 source mismatch: {name}")

    graph = TopologicalSorter()
    files = {}

    def visit(module):
        if module in files:
            return
        path = Path(*module.split(".")).with_suffix(".lean")
        text = (SOURCE / path).read_text(encoding="utf-8")
        match = FORBIDDEN.search(text)
        if match:
            line = text.count("\n", 0, match.start()) + 1
            raise ValueError(f"{path}:{line}: forbidden proof token {match[0]}")
        dependencies = [
            name for name in IMPORT.findall(text) if name.split(".")[0] in {"L14", "Mills017"}
        ]
        files[module] = path
        graph.add(module, *dependencies)
        for name in dependencies:
            visit(name)

    visit("Mills017")
    return files, graph


def check_contracts(lean, env, out):
    gate = SOURCE.parents[2] / "tools/skills/project-lemma-publication/scripts/referee_replay.py"
    inventory = SOURCE / "theorem-contracts.json"

    def command(contract):
        return [sys.executable, "-B", str(gate), str(contract), "--", lean, "-j1"]

    subprocess.run(command(inventory), cwd=out, env=env, check=True)
    wrong = json.loads(inventory.read_text(encoding="utf-8"))
    claim = next(claim for claim in wrong["claims"] if claim["id"] == "barker-unique")
    source_mass = "(23 : ℝ) / 7"
    if claim["type"].count(source_mass) != 1:
        raise ValueError("negative control could not identify the declared matching mass")
    claim["type"] = claim["type"].replace(source_mass, "(22 : ℝ) / 7")
    altered = out / "false-mass-contract.json"
    altered.write_text(json.dumps(wrong, ensure_ascii=False), encoding="utf-8")
    result = subprocess.run(command(altered), cwd=out, env=env, capture_output=True, encoding="utf-8")
    if result.returncode != 1 or "Mills017.barker_unique does not have the independently specified proposition" not in result.stdout + result.stderr:
        raise ValueError(f"false-mass control did not yield the expected type rejection\n{result.stdout}{result.stderr}")
    print("Rejected the altered matching mass 22/7.", flush=True)


def main():
    lean = str(Path(sys.argv[1]).resolve()) if len(sys.argv) > 1 else shutil.which("lean")
    if not lean:
        sys.exit("Pass the Lean 4.36.0 executable or run from lake env.")
    version = subprocess.check_output([lean, "--version"], text=True).strip()
    if "version 4.36.0," not in version:
        sys.exit(f"Expected Lean 4.36.0. Found {version}")
    print(version, flush=True)
    files, graph = sources()
    with tempfile.TemporaryDirectory(prefix="mills17-lean-") as temp:
        out = Path(temp)
        upstream = [str(Path(p).resolve()) for p in os.environ.get("LEAN_PATH", "").split(os.pathsep) if p]
        env = dict(os.environ, LEAN_PATH=os.pathsep.join([str(out), *upstream]))
        for module in graph.static_order():
            file = files[module]
            obj = out / file.with_suffix(".olean")
            obj.parent.mkdir(parents=True, exist_ok=True)
            subprocess.run([lean, "-j1", "-DwarningAsError=true", "-o", str(obj), str(file)],
                           cwd=SOURCE, env=env, check=True)
            print(f"Built {module}", flush=True)
        check_contracts(lean, env, out)


if __name__ == "__main__":
    main()
