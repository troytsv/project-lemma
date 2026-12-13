"""Replay the seven- and eight-row proof and both statement checks in a fresh directory."""
import argparse
from hashlib import sha256
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parent
TOOLS = ROOT.parents[2] / "tools/skills/project-lemma-publication/scripts"
if not (TOOLS / "referee.py").is_file():
    raise SystemExit("Extract the full Problem 025 source archive with its tools directory before replay.")
sys.path.insert(0, str(TOOLS))
import formal_gate
import referee
import referee_statements

PROPOSITIONS = ROOT / "theorem-contracts.json"
CHANGES = ROOT / "changed-types.json"


def read(path):
    return json.loads(path.read_bytes())


def inputs():
    files = referee.module_sources(ROOT.parent)
    _, roots, claims = referee_statements.check_statement(ROOT.parent)
    if roots != ["Schedule"] or len(claims) != 10:
        raise ValueError("expected Schedule and 10 contracts")
    pins = read(ROOT / "sources.json")
    if len(files) != 55 or files.keys() != pins.keys():
        raise ValueError("expected the 55 source modules in sources.json")
    graph = {}
    for name, path in files.items():
        raw = path.read_bytes().replace(b"\r\n", b"\n")
        if sha256(raw).hexdigest() != pins[name]:
            raise ValueError(f"changed source: {name}")
        text = raw.decode("utf-8-sig")
        if referee.source_has_sorry(text):
            raise ValueError(f"proof placeholder: {name}")
        graph[name] = [m for m in re.findall(r"^import (\S+)", text, re.M)
                       if m != "Std" and not m.startswith("Mathlib.")]
    order = []

    def visit(name):
        if name not in order:
            for dependency in graph[name]:
                visit(dependency)
            order.append(name)

    visit("Schedule")
    if set(order) != files.keys():
        raise ValueError("unexpected modules outside the Schedule proof")
    return order


def changed_source():
    imports, claims = formal_gate.read_contracts(PROPOSITIONS)
    changes = read(CHANGES)
    bad = changes["claims"]
    original = {c["theorem"]: c["type"] for c in claims}
    if (changes["imports"] != imports or len(bad) != 38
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


def gate(cmd, env, out):
    subprocess.run([sys.executable, "-B", TOOLS / "referee_replay.py", PROPOSITIONS, "--", *cmd],
                   cwd=out, env=env, check=True)
    controls(cmd, env, out)


def build(cmd, packages, out):
    order = inputs()
    libs = [out]
    packages = packages.resolve(strict=True)
    pins = read(ROOT / "lake-manifest.json")["packages"]
    if len(pins) != 9:
        raise ValueError("expected nine pinned dependencies")
    for package in pins:
        checkout = packages / package["name"]
        rev = subprocess.check_output(["git", "-C", checkout, "rev-parse", "HEAD"], text=True)
        if rev.strip() != package["rev"]:
            raise ValueError(f"wrong revision for {checkout.name}")
        libs.append(checkout / ".lake/build/lib/lean")
    env = dict(os.environ, LEAN_NUM_THREADS="1", LEAN_PATH=os.pathsep.join(map(str, libs)))
    for name in order:
        result = subprocess.run([*cmd, "-DwarningAsError=true", "-o", out / (name + ".olean"),
                                 name + ".lean"], cwd=ROOT, env=env,
                                stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
        (out / (name + ".log")).write_bytes(result.stdout)
        if result.returncode:
            raise RuntimeError(f"{name} failed\n" + result.stdout.decode("utf-8", "replace"))
        print(f"Built {name}", flush=True)
    gate(cmd, env, out)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lean", default=shutil.which("lean"))
    parser.add_argument("--packages", type=Path, default=ROOT / ".lake/packages")
    parser.add_argument("--output", type=Path, help="new directory to retain objects and logs")
    args = parser.parse_args()
    if not args.lean:
        parser.error("run in lake env or supply --lean")
    lean = Path(args.lean).absolute()
    version = subprocess.check_output([lean, "--version"], text=True).strip()
    if "version 4.36.0," not in version:
        raise ValueError(f"expected Lean 4.36.0, found {version}")
    print(version, flush=True)
    cmd = [str(lean), "-j1", "-M8192"]
    if args.output:
        out = args.output.resolve()
        out.mkdir(parents=True, exist_ok=False)
        build(cmd, args.packages, out)
    else:
        with TemporaryDirectory(prefix="zebra025-") as out:
            build(cmd, args.packages, Path(out))


if __name__ == "__main__":
    main()
