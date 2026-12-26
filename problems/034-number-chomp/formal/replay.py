"""Serial source replay, kernel dependency check and referee audit for Problem 034."""
import argparse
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


HERE = Path(__file__).resolve().parent
PROBLEM = HERE.parent
TOOLS = HERE.parents[2] / "tools/skills/project-lemma-publication/scripts"
if not (TOOLS / "referee_replay.py").is_file():
    raise SystemExit("Extract the entire archive including its tools directory.")
sys.path.insert(0, str(TOOLS))
import formal_gate
import referee
import referee_statements

CONTRACTS = HERE / "theorem-contracts.json"
ROOTS = ["Reduction", "SevenBits"]
REQUIRED = {
    "Chomp.Loom.number_chomp",
    "Chomp.Loom.gap_reduction",
    "Chomp.Loom.table_winner",
    "Chomp.Loom.exactShape",
    "Chomp.Loom.Cost.encoded_reduction",
    "Chomp.Loom.Cost.edge_list",
    "Chomp.Loom.Cost.two_graphs",
    "Chomp.Loom.Cost.repricing",
    "Chomp.Loom.Cost.polynomial_time",
    "Chomp.Loom.Cost.table_time",
    "Chomp.Seven.example_word",
}
FLAGS = ["-j1", "-M1800" if os.name == "nt" else "-M2500",
         "-DElab.async=false", "-DwarningAsError=true"]
FORBIDDEN = re.compile(
    r"\b(sorry|admit|axiom|native_decide|native|unsafe|partial|opaque|run_cmd|run_tac|"
    r"extern|implemented_by|skipKernelTC|elab|macro|meta)\b"
)


def require(ok, message):
    if not ok:
        raise ValueError(message)


def digest(path):
    return sha256(path.read_bytes()).hexdigest()


def check_inputs():
    _, imports, claims = referee_statements.check_statement(PROBLEM)
    require(imports == ROOTS and len(claims) == 60
            and REQUIRED <= {c["theorem"] for c in claims},
            "incomplete proof inventory")
    require((HERE / "lean-toolchain").read_text().strip() == "leanprover/lean4:v4.36.0",
            "unexpected toolchain pin")
    pins = json.loads((HERE / "sources.json").read_bytes())
    sources = referee.module_sources(PROBLEM)
    require(len(pins) == 179 and pins.keys() == sources.keys(), "source inventory differs")
    graph = {}
    for name, path in sources.items():
        pin = pins[name]
        require(path == HERE / f"{name}.lean" and digest(path) == pin["sha256"],
                f"{name}: wrong path or source hash")
        source = path.read_text(encoding="utf-8")
        require(not FORBIDDEN.search(source), f"{name}: review source")
        parents = re.findall(r"^import (\w+)$", source, flags=re.M)
        require(parents and parents == pin["imports"], f"{name}: imports differ")
        require(set(parents) <= sources.keys() | {"Init"}, f"{name}: nonlocal import")
        graph[name] = [p for p in parents if p != "Init"]
    pending, seen = list(imports), set()
    while pending:
        name = pending.pop()
        if name not in seen:
            seen.add(name)
            pending.extend(graph[name])
    require(seen == pins.keys(), "source outside the advertised proof dependencies")
    order = list(TopologicalSorter(graph).static_order())
    edits = json.loads((HERE / "alterations.json").read_bytes())
    require(edits.keys() == {c["id"] for c in claims}, "altered statement inventory differs")
    changes = []
    for c in claims:
        value = edits[c["id"]]
        require(isinstance(value, str) and value.strip() and value != c["type"],
                f"invalid alteration of {c['id']}")
        changes.append(dict(c, type=value))
    return pins, order, claims, changes


def run(cmd, out, env, log, expected=0):
    job = subprocess.run(cmd, cwd=out, env=env, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    (out / log).write_bytes(job.stdout)
    text = job.stdout.decode("utf-8").replace("\r\n", "\n")
    require(job.returncode == expected, f"{log}: exit code {job.returncode}\n{text}")
    return text


def build(cmd, out, env, pins, order):
    objects = {}
    for i, name in enumerate(order, 1):
        src = out / f"{name}.lean"
        obj = out / f"{name}.olean"
        shutil.copyfile(HERE / src.name, src)
        require(digest(src) == pins[name]["sha256"], f"changed input {name}")
        require(not obj.exists(), f"existing object {name}")
        text = run([*cmd, "-o", obj.name, src.name], out, env, f"{name}.log")
        require(not text and obj.is_file(), f"{name}: unexpected build result\n{text}")
        objects[name] = digest(obj)
        print(f"Built {i}/{len(order)} {name}", flush=True)
    return objects


def kernel_check(cmd, out, env, pins, claims):
    code = (HERE / "audit/Kernel.lean.in").read_text(encoding="utf-8")
    code = code.replace("$IMPORTS", ", ".join("{module := `" + n + "}" for n in ROOTS))
    code = code.replace("$MODULES", " ".join(sorted(pins)))
    code = code.replace("$ROOTS", " ".join(c["theorem"] for c in claims))
    (out / "Kernel.lean").write_bytes(code.encode())
    text = run([*cmd, "Kernel.lean"], out, env, "kernel.log")
    lines = text.splitlines()
    matches = [re.fullmatch(r"used (\w+) (\d+) of (\d+)", line) for line in lines[:-1]]
    require(len(lines) == len(pins) + 1 and all(matches), f"missing dependency data\n{text}")
    require({m[1] for m in matches} == pins.keys(), "kernel import coverage mismatch")
    require(all(0 < int(m[2]) <= int(m[3]) for m in matches), "unexpected module count")
    summary = re.fullmatch(rf"replayed {len(claims)} roots, {len(pins)} modules, "
                           r"(\d+) constants, (\d+) theorems", lines[-1])
    require(summary and int(summary[1]) >= int(summary[2]) >= len(claims),
            f"kernel replay did not complete\n{text}")
    print(lines[-1], flush=True)
    return sum(int(m[3]) for m in matches)


def altered_types(cmd, out, env, changes):
    # Keep only the definitional comparisons. Syntax errors and timeouts must fail here.
    code = formal_gate.lean_source(ROOTS, changes)
    lines = [line for line in code.splitlines() if not line.startswith(("example ", "#print "))]
    (out / "ChangedTypes.lean").write_bytes(("\n".join(lines) + "\n").encode())
    marks = [i for i, line in enumerate(lines, 1) if line.startswith("run_cmd ")]
    expected = [
        f"ChangedTypes.lean:{i}:0: error: {c['theorem']} does not have the independently specified proposition"
        for i, c in zip(marks, changes, strict=True)
    ]
    text = run([*cmd, "ChangedTypes.lean"], out, env, "alterations.log", expected=1)
    require(text.splitlines() == expected, f"unexpected altered-type results\n{text}")
    print(f"Rejected {len(changes)} altered propositions at the intended comparisons.", flush=True)


def audit(cmd, out, env, pins, claims, changes):
    declared = kernel_check(cmd, out, env, pins, claims)
    statement = run([*cmd, PROBLEM / "Statement.lean"], out, env, "statement.log")
    require(not statement, f"unexpected statement diagnostics\n{statement}")
    gate = run([sys.executable, "-B", TOOLS / "referee_replay.py", CONTRACTS, "--", *cmd],
               out, env, "referee.log")
    print(gate, end="", flush=True)
    require(f"PASS module axiom audit | {len(pins)} modules | {declared} kernel declarations" in gate
            and f"PASS statement contracts | {len(claims)} exact theorem types" in gate
            and gate.count("| axioms:") == 4 * len(claims), "incomplete referee audit")
    altered_types(cmd, out, env, changes)


def replay(lean, out, data):
    pins, order, claims, changes = data
    binary = shutil.which(lean)
    require(binary, "Supply --lean or put Lean 4.36.0 on PATH.")
    binary = Path(binary).absolute()
    shutil.copyfile(HERE / "lean-toolchain", out / "lean-toolchain")
    env = dict(os.environ, LEAN_PATH=str(out), LEAN_NUM_THREADS="1", PYTHONUTF8="1")
    env.pop("LEAN_SRC_PATH", None)
    version = run([binary, "--version"], out, env, "version.log")
    require("version 4.36.0," in version, f"expected Lean 4.36.0, found {version}")
    print(version.strip(), *FLAGS, flush=True)
    cmd = [binary, *FLAGS]
    objects = build(cmd, out, env, pins, order)
    audit(cmd, out, env, pins, claims, changes)
    require(check_inputs() == data, "inputs changed during replay")
    for name, before in objects.items():
        require(digest(out / f"{name}.olean") == before, f"{name}: changed object")
        require(digest(out / f"{name}.lean") == pins[name]["sha256"], f"{name}: changed build source")
    (out / "objects.json").write_bytes((json.dumps(objects, sort_keys=True, indent=2) + "\n").encode())
    print(f"PASS Number Chomp | {len(pins)} modules | {len(claims)} contracts | {len(changes)} rejections")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lean", default="lean", help="Lean 4.36.0 executable")
    parser.add_argument("--output", type=Path, help="create this new directory and retain the build")
    parser.add_argument("--check", action="store_true", help="check inputs only, without running Lean")
    args = parser.parse_args()
    data = check_inputs()
    print(f"Checked {len(data[0])} source pins, imports and {len(data[2])} statement entries.", flush=True)
    if args.check:
        return
    if args.output:
        out = args.output.resolve()
        out.mkdir(parents=True, exist_ok=False)
        replay(args.lean, out, data)
    else:
        with TemporaryDirectory(prefix="chomp034-") as directory:
            replay(args.lean, Path(directory), data)


if __name__ == "__main__":
    main()
