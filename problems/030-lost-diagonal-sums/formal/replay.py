"""Rebuild one proof at a time, audit the entire closure and challenge its public types."""
import argparse
from graphlib import TopologicalSorter
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
from tempfile import TemporaryDirectory
import time

ROOT = Path(__file__).resolve().parent
TOOLS = ROOT.parents[2] / "tools/skills/project-lemma-publication/scripts"
sys.path.insert(0, str(TOOLS))
import formal_gate
import referee
import referee_statements

CONTRACT = ROOT / "theorem-contracts.json"
NEGATIVES = ROOT / "changed-types.json"
EXTERNAL = {
    "Mathlib.Algebra.Field.ZMod",
    "Mathlib.Algebra.Order.BigOperators.Ring.Finset",
    "Mathlib.Data.Finset.Prod",
    "Mathlib.Data.ZMod.Basic",
    "Mathlib.GroupTheory.OrderOfElement",
    "Mathlib.Tactic.Abel",
    "Mathlib.Tactic.IntervalCases",
    "Mathlib.Tactic.Linarith",
    "Mathlib.Tactic.NormNum.Prime",
    "Mathlib.Tactic.Ring",
}
PIN = "611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9"
MODULES, CLAIMS = 35, 29


def upstream(binary, packages):
    # The package roots can point to a dependency-only cache on a different drive.
    env = os.environ.copy()
    for key in ("LEAN_SYSROOT", "LEAN_PATH", "LEAN_SRC_PATH", "ELAN_TOOLCHAIN"):
        env.pop(key, None)

    def query(exe, flag):
        return subprocess.check_output([exe, flag], cwd=ROOT, env=env, text=True).strip()

    prefix = Path(query(binary, "--print-prefix"))
    lean = prefix / "bin" / ("lean.exe" if os.name == "nt" else "lean")
    version = query(lean, "--version")
    if "version 4.36.0," not in version or query(lean, "--githash") != PIN:
        raise ValueError(f"unrecognized compiler: {version}")
    print(version, flush=True)
    manifest = json.loads((ROOT / "lake-manifest.json").read_bytes())["packages"]
    if len({p["name"] for p in manifest}) != len(manifest) or len(manifest) != 9:
        raise ValueError("expected nine distinct pinned packages")
    paths = []
    for p in manifest:
        name = p["name"]
        checkout = packages / name
        rev = subprocess.check_output(["git", "-C", checkout, "rev-parse", "HEAD"], text=True).strip()
        if rev != p["rev"]:
            raise ValueError(f"{name} has revision {rev}, expected {p['rev']}")
        print(f"Upstream {name} {rev}", flush=True)
        lib = checkout / ".lake/build/lib/lean"
        if lib.is_dir():
            paths.append(lib)
        elif name != "Cli":
            raise ValueError(f"missing cached library {name}")
    for mod in sorted(EXTERNAL):
        rel = Path(*mod.split(".")).with_suffix(".olean")
        if not any((p / rel).is_file() for p in [prefix / "lib/lean", *paths]):
            raise ValueError(f"missing upstream module {mod}")
    # Paper 028 measured higher import memory on Linux. Keep its platform limits.
    limit = "-M6144" if sys.platform == "linux" else "-M2850"
    return [str(lean), "-j1", "-DElab.async=false", limit], env, paths


def inputs():
    files = referee.module_sources(ROOT.parent)
    _, roots, claims = referee_statements.check_statement(ROOT.parent)
    if len(files) != MODULES or len({n.casefold() for n in files}) != MODULES or len(claims) != CLAIMS:
        raise ValueError("unexpected proof module or statement count")
    graph = {}
    external = set()
    for name, path in files.items():
        text = path.read_text(encoding="utf-8")
        if referee.source_has_sorry(text) or re.search(
            r"\b(admit|unsafe|axiom|opaque|native_decide|sorryAx|ofReduceBool|ofReduceNat|run_tac|implemented_by|extern|skipKernelTC)\b", text
        ):
            raise ValueError(f"forbidden proof source in {path}")
        deps = re.findall(r"^import ([\w.]+)\s*$", text, re.M)
        external.update(set(deps) & EXTERNAL)
        graph[name] = [d for d in deps if d not in EXTERNAL]
        if set(graph[name]) - files.keys():
            raise ValueError(f"unexpected import in {name}")
    if external != EXTERNAL:
        raise ValueError("unexpected dependency list")
    todo, used = list(roots), set()
    while todo:
        m = todo.pop()
        if m not in used:
            used.add(m)
            todo.extend(graph[m])
    if used != files.keys():
        raise ValueError("unreachable proof source")
    return files, list(TopologicalSorter(graph).static_order())


def controls(cmd, env, out):
    # A diagnostic from a syntax error or missing import is never a successful rejection.
    imports, claims = formal_gate.read_contracts(CONTRACT)
    alt, bad = formal_gate.read_contracts(NEGATIVES)
    if imports != alt or any(a["theorem"] != b["theorem"] or a["type"] == b["type"]
                             for a, b in zip(claims, bad, strict=True)):
        raise ValueError("invalid changed-type inventory")
    lines = formal_gate.lean_source(imports, bad).splitlines()
    lines = [s for s in lines if not s.startswith(("example ", "#print "))]
    marks = [i for i, line in enumerate(lines, 1) if line.startswith("run_cmd ")]
    expected = [
        f"ChangedTypes.lean:{i}:0: error: {c['theorem']} does not have the independently specified proposition"
        for i, c in zip(marks, bad, strict=True)
    ]
    (out / "ChangedTypes.lean").write_text("\n".join(lines) + "\n", encoding="utf-8")
    r = subprocess.run([*cmd, "ChangedTypes.lean"], cwd=out, env=env, capture_output=True,
                       encoding="utf-8", errors="replace")
    log = r.stdout + r.stderr
    (out / "changed.log").write_text(log, encoding="utf-8")
    if r.returncode != 1 or log.splitlines() != expected:
        raise ValueError(f"unexpected diagnostics for the changed propositions\n{log}")
    print(f"Rejected {len(bad)} changed types at the intended comparisons.", flush=True)


def build(cmd, env, paths, files, order, out):
    env["LEAN_PATH"] = os.pathsep.join(str(p) for p in [out, *paths])
    for i, name in enumerate(order, 1):
        t = time.monotonic()
        path = files[name].relative_to(ROOT)
        subprocess.run([*cmd, "-DwarningAsError=true", "-o", out / path.with_suffix(".olean"), path],
                       cwd=ROOT, env=env, check=True)
        sha = hashlib.sha256((out / path.with_suffix(".olean")).read_bytes()).hexdigest()
        print(f"{i}/{len(order)} {name} {time.monotonic()-t:.2f}s object={sha}", flush=True)
    subprocess.run([sys.executable, "-B", TOOLS / "referee_replay.py", CONTRACT, "--", *cmd],
                   cwd=out, env=env, check=True)
    controls(cmd, env, out)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output", type=Path, help="retain objects in a new directory")
    parser.add_argument("--lean", default=shutil.which("lean"), help="Lean 4.36.0 executable")
    parser.add_argument("--packages", type=Path, default=ROOT / ".lake/packages",
                        help="upstream package checkouts with pinned library builds")
    parser.add_argument("--preflight", action="store_true", help="only inspect sources and dependencies")
    args = parser.parse_args()
    if not args.lean:
        parser.error("provide --lean or put Lean 4.36.0 on PATH")
    cmd, env, paths = upstream(args.lean, args.packages.resolve())
    files, order = inputs()
    print(f"Preflight passed for {len(order)} modules and {CLAIMS} statements.", flush=True)
    if args.preflight:
        return
    if args.output:
        out = args.output.resolve()
        out.mkdir(parents=True, exist_ok=False)
        build(cmd, env, paths, files, order, out)
    else:
        with TemporaryDirectory(prefix="loss030-") as out:
            build(cmd, env, paths, files, order, Path(out))


if __name__ == "__main__":
    main()
