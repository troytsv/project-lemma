"""Rebuild Problem 004 and audit its theorem contracts in the pinned Lake environment."""

import argparse
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile
import time


FORMAL = Path(__file__).resolve().parent
PROJECT = FORMAL.parents[2]
MODULES = (
    "Basics",
    "IntegerExpansion",
    "Rectify",
    "Critical",
    "Specification",
    "Problem004",
    "TriangleLabels",
    "RemovalEstimate",
    "UniformCutoff",
    "FreimanTransfer",
    "FiveLinearCertificate",
    "FiveTemplateCore",
    "FiveReflectionData",
    "FiveReflectionChecked",
    "FiveBridge",
    "FiveSmall",
    "FiveReflectionTheorem",
)


def overlay_objects(overlay):
    artifacts = {}
    for obj in (overlay / "Mathlib").rglob("*.olean"):
        stem = obj.with_suffix("")
        parts = [str(p) for ext in (".olean", ".olean.server", ".olean.private")
                 if (p := stem.with_suffix(ext)).is_file()]
        ir = [str(p) for ext in (".ir.sig", ".ir") if (p := stem.with_suffix(ext)).is_file()]
        artifacts[".".join(stem.relative_to(overlay).parts)] = [parts, ir]
    if not artifacts:
        raise SystemExit(f"No Mathlib objects found under {overlay}.")
    return artifacts


def lean_command(lean, out, module, artifacts):
    command = [lean, "-j1", "-DwarningAsError=true"]
    if artifacts:
        setup = out / (module + ".setup.json")
        setup.write_text(
            json.dumps(dict(name=module, isModule=False, importArts=artifacts,
                            options={}, plugins=[], dynlibs=[])),
            encoding="utf-8",
        )
        command.extend(["--setup", str(setup)])
    return command


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--overlay", type=Path, help="Additional locally built pinned Mathlib objects")
    args = parser.parse_args()
    lean = shutil.which("lean")
    pinned = os.environ.get("LEAN_PATH")
    if not lean or not pinned:
        raise SystemExit("Run with Lean 4.36.0 in the pinned Problem 001 Lake environment.")
    version = subprocess.check_output([lean, "--version"], text=True).strip()
    print(version, flush=True)
    if "version 4.36.0," not in version:
        raise SystemExit("Expected Lean 4.36.0.")

    upstream = [str(Path(path).resolve()) for path in pinned.split(os.pathsep) if path]
    artifacts = overlay_objects(args.overlay.resolve(strict=True)) if args.overlay else {}
    gate = PROJECT / "tools/skills/project-lemma-publication/scripts/referee_replay.py"
    with tempfile.TemporaryDirectory(prefix="lemma-004-lean-") as directory:
        out = Path(directory).resolve()
        env = dict(os.environ, LEAN_PATH=os.pathsep.join([str(out), *upstream]))
        for module in MODULES:
            command = lean_command(lean, out, module, artifacts)
            start = time.monotonic()
            subprocess.run(
                [*command, "-o", str(out / (module + ".olean")), module + ".lean"],
                cwd=FORMAL, env=env, check=True,
            )
            print(f"PASS {module} in {time.monotonic() - start:.2f}s", flush=True)
        command = lean_command(lean, out, "PublicationGate", artifacts)
        start = time.monotonic()
        subprocess.run(
            [sys.executable, "-B", str(gate), str(FORMAL / "theorem-contracts.json"),
             "--", *command],
            cwd=out, env=env, check=True,
        )
        print(f"PASS PublicationGate in {time.monotonic() - start:.2f}s", flush=True)


if __name__ == "__main__":
    main()
