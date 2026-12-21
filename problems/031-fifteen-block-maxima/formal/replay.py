"""Rebuild one proof at a time, audit the entire closure and challenge its public types."""
import argparse
from graphlib import TopologicalSorter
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
LIBRARY = re.compile(r"Mathlib(?:\.[a-zA-Z0-9_]+)+")


def inputs():
    files = referee.module_sources(ROOT.parent)
    _, roots, claims = referee_statements.check_statement(ROOT.parent)
    if len(files) != 82 or len({n.casefold() for n in files}) != 82 or len(claims) != 25:
        raise ValueError("expected 82 distinct modules and 25 statements")
    graph = {}
    for name, path in files.items():
        text = path.read_text(encoding="utf-8")
        if referee.source_has_sorry(text) or re.search(
            r"\b(admit|unsafe|axiom|opaque|native_decide|ofReduceBool|ofReduceNat|run_tac)\b", text
        ):
            raise ValueError(f"forbidden proof source in {path}")
        deps = re.findall(r"^import ([\w.]+)\s*$", text, re.M)
        if not deps or len(deps) != len(re.findall(r"^import\b", text, re.M)):
            raise ValueError(f"unsupported import syntax in {name}")
        graph[name] = [d for d in deps if not LIBRARY.fullmatch(d)]
        if set(graph[name]) - files.keys():
            raise ValueError(f"unexpected import in {name}")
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


def build(cmd, out):
    files, order = inputs()
    libraries = [str(Path(s).resolve()) for s in os.environ["LEAN_PATH"].split(os.pathsep) if s]
    env = dict(os.environ, LEAN_PATH=os.pathsep.join([str(out), *libraries]))
    for i, name in enumerate(order, 1):
        t = time.monotonic()
        path = files[name].relative_to(ROOT)
        subprocess.run([*cmd, "-DwarningAsError=true", "-o", out / path.with_suffix(".olean"), path],
                       cwd=ROOT, env=env, check=True)
        print(f"{i}/{len(order)} {name} {time.monotonic()-t:.2f}s", flush=True)
    subprocess.run([sys.executable, "-B", TOOLS / "referee_replay.py", CONTRACT, "--", *cmd],
                   cwd=out, env=env, check=True)
    controls(cmd, env, out)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output", type=Path, help="retain objects in a new directory")
    args = parser.parse_args()
    lean = shutil.which("lean")
    if not lean or not os.environ.get("LEAN_PATH"):
        parser.error("use lake env or supply pinned Lean and a dependency-only LEAN_PATH")
    version = subprocess.check_output([lean, "--version"], text=True).strip()
    if "version 4.36.0," not in version:
        raise ValueError(f"expected Lean 4.36.0, found {version}")
    print(version, flush=True)
    cmd = [lean, "-j1", "-DElab.async=false", "-M2450"]
    if args.output:
        out = args.output.resolve()
        out.mkdir(parents=True, exist_ok=False)
        build(cmd, out)
    else:
        with TemporaryDirectory(prefix="fifteenmax-") as out:
            build(cmd, Path(out))


if __name__ == "__main__":
    main()
