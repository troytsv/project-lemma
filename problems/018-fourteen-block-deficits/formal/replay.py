"""Build the local Lean source closure and audit its literal theorem contracts."""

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
VENDORED = {"L14", "Mills017"}


def sources():
    provenance = json.loads(
        (SOURCE / "Verification/mills017-provenance.json").read_text(encoding="utf-8")
    )
    hashes = provenance["sha256"]
    graph = TopologicalSorter()
    files = {}
    vendored = set()

    def visit(module):
        if module in files:
            return
        prefix = module.split(".")[0]
        path = Path(*module.split(".")).with_suffix(".lean")
        raw = (SOURCE / path).read_bytes().replace(b"\r\n", b"\n")
        if prefix in VENDORED:
            name = path.as_posix()
            vendored.add(name)
            if hashlib.sha256(raw).hexdigest() != hashes.get(name):
                raise ValueError(f"vendored source differs from the Problem 017 tag: {name}")
        text = raw.decode("utf-8")
        match = FORBIDDEN.search(text)
        if match:
            line = text.count("\n", 0, match.start()) + 1
            raise ValueError(f"{path}:{line}: forbidden proof token {match[0]}")
        dependencies = [
            name for name in IMPORT.findall(text) if name.split(".")[0] in VENDORED | {"Mills018"}
        ]
        files[module] = path
        graph.add(module, *dependencies)
        for name in dependencies:
            visit(name)

    visit("Mills018")
    visit("Mills018.Completion.Transition")
    present = {
        path.relative_to(SOURCE).as_posix()
        for namespace in VENDORED
        for path in (SOURCE / namespace).rglob("*.lean")
    }
    if present != vendored or hashes.keys() != vendored:
        raise ValueError("the vendored sources and provenance must equal the local import closure")
    return files, graph


def check_contracts(lean, env, out):
    gate = SOURCE.parents[2] / "tools/skills/project-lemma-publication/scripts/referee_replay.py"
    inventory = SOURCE / "theorem-contracts.json"

    def command(contract):
        return [sys.executable, "-B", str(gate), str(contract), "--", lean, "-j1"]

    subprocess.run(command(inventory), cwd=out, env=env, check=True)
    original = json.loads(inventory.read_text(encoding="utf-8"))
    controls = [
        ("exact-364-111", "} 15", "} 14", "fourteen substituted for the minimum fifteen"),
        ("eventual-maximum", "18, 19}", "18, 20}", "residue 20 substituted for residue 19"),
        ("explicit-maximum", "364 ≤ k", "363 ≤ k", "cutoff 363 substituted for cutoff 364"),
        ("sharper-maximum", "112 ≤ k", "111 ≤ k", "cutoff 111 substituted for cutoff 112"),
        ("reduced-list", "90, 111}", "90, 110}", "capacity 110 substituted for 111"),
        ("cutoff", "7 ≤ k", "6 ≤ k", "six without historical premises"),
        ("first-fifteen", " + 1", " + 2", "second order substituted for the first"),
        ("transition", "13 * k < 4", "13 * k ≤ 4", "closed lower endpoint"),
        ("historical", "Fin 19", "Fin 18", "changed historical premise"),
        ("real-copy", "1320 ≤", "1319 ≤", "a smaller required mass"),
        ("minimum-295", "} 15", "} 14", "fourteen substituted at order 295"),
    ]
    for ident, before, after, label in controls:
        claim = next(claim for claim in original["claims"] if claim["id"] == ident)
        if claim["type"].count(before) != 1:
            raise ValueError(f"negative control for {ident} could not identify its replacement site")
        changed = dict(claim, type=claim["type"].replace(before, after))
        wrong = {"imports": original["imports"], "claims": [changed]}
        altered = out / f"false-{ident}-contract.json"
        altered.write_text(json.dumps(wrong, ensure_ascii=False), encoding="utf-8")
        result = subprocess.run(command(altered), cwd=out, env=env, capture_output=True, encoding="utf-8")
        expected = f"{claim['theorem']} does not have the independently specified proposition"
        if result.returncode != 1 or expected not in result.stdout + result.stderr:
            raise ValueError(f"{label} did not yield the expected type rejection\n{result.stdout}{result.stderr}")
        print(f"Rejected the contract with {label}.", flush=True)


def main():
    lean = str(Path(sys.argv[1]).resolve()) if len(sys.argv) > 1 else shutil.which("lean")
    if not lean:
        sys.exit("Pass the Lean 4.36.0 executable or run from lake env.")
    version = subprocess.check_output([lean, "--version"], text=True).strip()
    if "version 4.36.0," not in version:
        sys.exit(f"Expected Lean 4.36.0. Found {version}")
    print(version, flush=True)
    files, graph = sources()
    with tempfile.TemporaryDirectory(prefix="mills18-lean-") as temp:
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
