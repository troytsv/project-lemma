"""Build the two proof roots from source, check every declaration and test the contracts."""
import argparse
from concurrent.futures import FIRST_COMPLETED, ThreadPoolExecutor, wait
from graphlib import TopologicalSorter
from hashlib import sha256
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

PROPOSITIONS = ROOT / "theorem-contracts.json"
CHANGES = ROOT / "changed-types.json"
IMPORT = re.compile(r"^(?:public )?import ([\w.]+)\s*$", re.MULTILINE)


def read(path):
    return json.loads(path.read_bytes())


def inputs():
    files = referee.module_sources(ROOT.parent)
    if len(files) != 148 or len({n.casefold() for n in files}) != len(files):
        raise ValueError("expected 148 distinct proof modules")
    _, roots, claims = referee_statements.check_statement(ROOT.parent)
    if len(claims) != 26:
        raise ValueError("expected twenty-six contracts")
    expected = read(ROOT / "provenance.json")["sha256"]
    inherited = {}
    graph = {}
    for name, path in files.items():
        raw = path.read_bytes().replace(b"\r\n", b"\n")
        if name.split(".")[0] in {"Mills018", "Mills017", "L14"}:
            inherited[path.relative_to(ROOT).as_posix()] = sha256(raw).hexdigest()
        text = raw.decode("utf-8")
        if referee.source_has_sorry(text):
            raise ValueError(f"proof placeholder in {path}")
        graph[name] = [n for n in IMPORT.findall(text) if not n.startswith("Mathlib.")]
        if set(graph[name]) - files.keys():
            raise ValueError(f"missing local dependency of {name}")
    if len(expected) != 55 or inherited != expected:
        raise ValueError("source mismatch against the Problem 018 v5.0.0 inventory")
    reached = set()
    stack = list(roots)
    while stack:
        name = stack.pop()
        if name not in reached:
            reached.add(name)
            stack.extend(graph[name])
    if reached != files.keys():
        raise ValueError(f"unexpected proof modules: {files.keys() - reached}")
    print("Matched all 55 inherited sources and the 148-module closure.", flush=True)
    return files, TopologicalSorter(graph)


def changed_source():
    imports, claims = formal_gate.read_contracts(PROPOSITIONS)
    changes = read(CHANGES)
    bad = changes["claims"]
    original = {c["theorem"]: c["type"] for c in claims}
    if (changes["imports"] != imports or len(bad) != 43
            or len({c["id"] for c in bad}) != len(bad)
            or any(c["type"] == original[c["theorem"]] for c in bad)):
        raise ValueError("invalid negative controls")
    # Use only definitional type comparisons. A failed elaboration must never pass as a rejection.
    lines = formal_gate.lean_source(imports, bad).splitlines()
    source = "\n".join(line for line in lines if not line.startswith(("example ", "#print "))) + "\n"
    source = source.replace("run_cmd ", "set_option maxHeartbeats 1000000 in\nrun_cmd ")
    markers = [i for i, line in enumerate(source.splitlines(), 1) if line.startswith("run_cmd ")]
    return source, {i: c["theorem"] for i, c in zip(markers, bad, strict=True)}


def controls(cmd, env, out):
    source, expected = changed_source()
    (out / "ChangedTypes.lean").write_text(source, encoding="utf-8", newline="\n")
    result = subprocess.run([*cmd, "ChangedTypes.lean"], cwd=out, env=env, capture_output=True,
                            encoding="utf-8", errors="replace")
    log = result.stdout + result.stderr
    (out / "changed.log").write_text(log, encoding="utf-8")
    failures = [f"ChangedTypes.lean:{line}:0: error: {name} does not have the independently specified proposition"
                for line, name in expected.items()]
    if result.returncode != 1 or log.splitlines() != failures:
        raise ValueError(f"unexpected diagnostics from changed propositions\n{log}")
    print(f"Rejected {len(failures)} changed types at the intended comparisons.", flush=True)


def build(cmd, jobs, out):
    files, graph = inputs()
    graph.prepare()
    libraries = [str(Path(path).resolve()) for path in os.environ.get("LEAN_PATH", "").split(os.pathsep) if path]
    env = dict(os.environ, LEAN_PATH=os.pathsep.join([str(out), *libraries]))

    def compile_module(name):
        path = files[name].relative_to(ROOT)
        obj = out / path.with_suffix(".olean")
        obj.parent.mkdir(parents=True, exist_ok=True)
        start = time.monotonic()
        result = subprocess.run([*cmd, "-DwarningAsError=true", "-o", obj, path], cwd=ROOT,
                                env=env, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
        obj.with_suffix(".log").write_bytes(result.stdout)
        if result.returncode:
            raise RuntimeError(f"{name} failed\n" + result.stdout.decode("utf-8", "replace"))
        print(f"Built {name} in {time.monotonic()-start:.2f}s", flush=True)
        return name

    with ThreadPoolExecutor(max_workers=jobs) as pool:
        active = set()
        queue = []
        while graph.is_active():
            queue.extend(sorted(graph.get_ready()))
            while queue and len(active) < jobs:
                active.add(pool.submit(compile_module, queue.pop(0)))
            done, active = wait(active, return_when=FIRST_COMPLETED)
            for future in done:
                graph.done(future.result())
    subprocess.run([sys.executable, "-B", TOOLS / "referee_replay.py", PROPOSITIONS, "--", *cmd],
                   cwd=out, env=env, check=True)
    controls(cmd, env, out)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lean", default=shutil.which("lean"))
    parser.add_argument("--jobs", type=int, choices=[1, 2], default=1)
    parser.add_argument("--output", type=Path, help="new directory to retain objects and compiler logs")
    args = parser.parse_args()
    if not args.lean:
        parser.error("run in lake env or provide --lean and the upstream LEAN_PATH")
    lean = Path(args.lean).resolve(strict=True)
    version = subprocess.check_output([lean, "--version"], text=True).strip()
    if "version 4.36.0," not in version:
        raise ValueError(f"expected Lean 4.36.0, found {version}")
    cmd = [str(lean), "-j1", "-M4000"]
    print(version, args.jobs, "worker(s), -j1 -M4000 each", flush=True)
    if args.output:
        out = args.output.resolve()
        out.mkdir(parents=True, exist_ok=False)
        build(cmd, args.jobs, out)
    else:
        with TemporaryDirectory(prefix="paircover22-") as out:
            build(cmd, args.jobs, Path(out))


if __name__ == "__main__":
    main()
