"""Rebuild and audit Problem 026 with Lean 4.36.0 and the Python standard library."""
import argparse
from concurrent.futures import ThreadPoolExecutor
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
TOOLS = HERE.parents[2] / "tools/skills/project-lemma-publication/scripts"
if not (TOOLS / "referee_replay.py").is_file():
    raise SystemExit("Extract the complete Problem 026 archive, including its tools directory.")
sys.path.insert(0, str(TOOLS))
import formal_gate
import referee
import referee_statements

CONTRACTS = HERE / "theorem-contracts.json"
SUMMARY = "total 11895, reachable project declarations 11737, nodes 3075, rows 75, domains 10"
FLAGS = ["-j1", "-M2500", "-DwarningAsError=true"]
MUTATIONS = [
    ("journal", "odd parameter", "a % 2 = 1", "a % 2 = 0"),
    ("play", "poison turn", ".B", ".A"),
    ("same-opening", "generator domain", "c < a", "c ≤ a"),
    ("same-winner", "winner", ".A", ".B"),
    ("interval", "last generator", "2*a-6", "2*a-5"),
    ("deletions", "last gap", "i-j≤5", "i-j≤4"),
    ("opening-cycle", "middle state", "171", "170"),
    ("sweep", "attack bound", "q ≤ k+2", "q ≤ k+1"),
    ("rows", "height bound", "k ≤ 10", "k ≤ 9"),
    ("classifier", "entry threshold", "39 ≤ a", "37 ≤ a"),
    ("opening", "offset", "wins a 6", "wins a 5"),
    ("arbitrary-cutoff", "opening", "11*a-8", "11*a-7"),
    ("refutation", "conjecture polarity", "¬ ", ""),
]


def require(ok, message):
    if not ok:
        raise ValueError(message)


def digest(path):
    return sha256(path.read_bytes()).hexdigest()


def inputs():
    _, roots, claims = referee_statements.check_statement(HERE.parent)
    require(roots == ["LinkSix"] and len(claims) == 14, "expected 14 LinkSix contracts")
    require((HERE / "lean-toolchain").read_text().strip() == "leanprover/lean4:v4.36.0",
            "unexpected toolchain pin")
    sources = referee.module_sources(HERE.parent)
    pins = json.loads((HERE / "sources.json").read_bytes())
    require(len(sources) == 101 and sources.keys() == pins.keys(), "source inventory differs")
    graph = {}
    for name, path in sources.items():
        data = path.read_bytes()
        require(sha256(data).hexdigest() == pins[name]["sha256"], f"{name}: SHA-256 mismatch")
        text = data.decode("utf-8-sig")
        require(not re.search(r"\b(admit|sorry|axiom|native_decide|native|unsafe|run_tac|run_cmd|"
                              r"implemented_by|extern|opaque)\b", text), f"{name}: review proof source")
        graph[name] = set(re.findall(r"^import\s+(\w+)\s*$", text, re.M))
        require(graph[name] <= sources.keys(), f"{name}: unexpected imports")
    reachable = set()
    pending = ["LinkSix"]
    while pending:
        name = pending.pop()
        if name not in reachable:
            reachable.add(name)
            pending.extend(graph[name])
    require(reachable == sources.keys(), "proof modules outside LinkSix")
    sorter = TopologicalSorter(graph)
    sorter.prepare()
    batches = []
    while sorter.is_active():
        batch = sorted(sorter.get_ready(), key=lambda n: (-sources[n].stat().st_size, n))
        batches.append(batch)
        sorter.done(*batch)
    return pins, batches


def run(cmd, out, env, log, expected=0):
    result = subprocess.run(cmd, cwd=out, env=env, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    (out / log).write_bytes(result.stdout)
    text = result.stdout.decode("utf-8").replace("\r\n", "\n")
    if result.returncode != expected:
        raise RuntimeError(f"{log} returned {result.returncode}\n{text}")
    return text


def check_reports(text, names, label):
    reports = referee.parse_axiom_reports(text)
    require(set(names) == reports.keys() and len(text.splitlines()) == len(names),
            f"{label}: unexpected axiom reports or diagnostics\n{text}")


def build(cmd, env, out, pins, batches, jobs):
    def compile_one(name):
        file = name + ".lean"
        obj = name + ".olean"
        shutil.copyfile(HERE / file, out / file)
        require(digest(out / file) == pins[name]["sha256"], f"changed input {file}")
        require(not (out / obj).exists(), f"unexpected object {obj}")
        log = run([*cmd, "-o", obj, file], out, env, name + ".log")
        check_reports(log, pins[name]["reports"], name)
        require((out / obj).is_file(), f"missing {obj}")
        print(f"Built {name}", flush=True)

    with ThreadPoolExecutor(max_workers=jobs) as pool:
        for batch in batches:
            list(pool.map(compile_one, batch))


def negative_checks(cmd, env, out):
    imports, claims = formal_gate.read_contracts(CONTRACTS)
    original = {c["id"]: c for c in claims}
    altered = []
    for key, _, old, new in MUTATIONS:
        claim = original[key].copy()
        require(old in claim["type"], f"mutation target missing in {key}")
        claim["type"] = claim["type"].replace(old, new, 1)
        altered.append(claim)
    # Keep exactly the definitional comparisons. A syntax error cannot pass as a rejection.
    lines = [s for s in formal_gate.lean_source(imports, altered).splitlines()
             if not s.startswith(("example ", "#print "))]
    (out / "Wrong.lean").write_bytes(("\n".join(lines) + "\n").encode())
    locations = [i for i, line in enumerate(lines, 1) if line.startswith("run_cmd ")]
    expected = [
        f"Wrong.lean:{i}:0: error: {claim['theorem']} does not have the independently specified proposition"
        for i, claim in zip(locations, altered, strict=True)
    ]
    log = run([*cmd, "Wrong.lean"], out, env, "negative.log", expected=1)
    require(len(expected) == 13 and log.splitlines() == expected, f"unexpected diagnostics\n{log}")
    for (_, reason, _, _), error in zip(MUTATIONS, expected, strict=True):
        print(f"rejected {reason} | {error}")


def audit(cmd, env, out, pins):
    (out / "modules.txt").write_bytes(("\n".join(sorted(pins)) + "\n").encode())
    for name in ["Inspect.lean", "Damage.lean"]:
        shutil.copyfile(HERE / "audit" / (name + ".in"), out / name)
    inspection = run([*cmd, "Inspect.lean"], out, env, "inspect.log")
    expected = [f"module {n} {pins[n]['declarations']}" for n in sorted(pins)]
    require(inspection.splitlines() == expected + [SUMMARY], f"dependency check failed\n{inspection}")
    print(SUMMARY, flush=True)
    damage = run([*cmd, "Damage.lean"], out, env, "damage.log")
    check_reports(damage, ["Six.healthy", "Six.detectsHop", "Six.detectsLoop", "Six.detectsDomain",
                           "Six.detectsEnd"], "damage controls")
    print(damage, end="", flush=True)
    gate = run([sys.executable, "-B", TOOLS / "referee_replay.py", CONTRACTS, "--", *cmd],
               out, env, "referee.log")
    print(gate, end="", flush=True)
    require("PASS module axiom audit | 101 modules | 11895 kernel declarations" in gate
            and "PASS statement contracts | 14 exact theorem types" in gate
            and gate.count("| axioms:") == 56, "incomplete referee audit")
    negative_checks(cmd, env, out)


def replay_objects(checker, env, out, pins, jobs):
    # Separate invocations avoid relying on leanchecker's multi-target mode.
    def replay_one(name):
        text = run([checker, "--verbose", name], out, env, name + ".kernel.log")
        require(text.strip() == "replaying " + name, f"{name}: unexpected checker output\n{text}")
        print("Replayed", name, flush=True)

    with ThreadPoolExecutor(max_workers=jobs) as pool:
        list(pool.map(replay_one, sorted(pins, key=lambda n: -(HERE / (n + ".lean")).stat().st_size)))


def replay(args, out, pins, batches):
    binary = shutil.which(args.lean)
    require(binary, "Lean not found. Supply --lean or add Lean 4.36.0 to PATH.")
    lean = Path(binary).absolute()
    checker = shutil.which("leanchecker", path=str(lean.parent))
    require(not args.kernel or checker, "pass --lean with the full toolchain path for --kernel")
    shutil.copyfile(HERE / "lean-toolchain", out / "lean-toolchain")
    env = dict(os.environ, LEAN_PATH=str(out), LEAN_NUM_THREADS="1", PYTHONUTF8="1")
    version = run([lean, "--version"], out, env, "version.log")
    require("version 4.36.0," in version, f"expected Lean 4.36.0, found {version}")
    print(version.strip(), *FLAGS, "workers", args.jobs, flush=True)
    cmd = [lean, *FLAGS]
    build(cmd, env, out, pins, batches, args.jobs)
    objects = {n: digest(out / (n + ".olean")) for n in pins}
    print("Checked 122 in-source axiom reports.", flush=True)
    audit(cmd, env, out, pins)
    if args.kernel:
        replay_objects(checker, env, out, pins, args.jobs)
    for name, before in objects.items():
        require(digest(out / (name + ".olean")) == before, f"{name}: object changed")
    (out / "objects.json").write_bytes((json.dumps(objects, indent=2) + "\n").encode())
    print("Passed 101 modules, 11895 declarations, 14 exact contracts, 13 rejected mutations, 4 damage controls")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lean", default="lean", help="Lean 4.36.0 executable")
    parser.add_argument("--jobs", type=int, choices=range(1, 7), default=1)
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--check", action="store_true", help="check source pins, imports and sheet only")
    mode.add_argument("--kernel", action="store_true", help="also run leanchecker on each fresh object")
    parser.add_argument("--output", type=Path, help="new directory for objects and logs")
    args = parser.parse_args()
    pins, batches = inputs()
    print("Source hashes, complete LinkSix import graph and statement inventory passed.", flush=True)
    if args.check:
        return
    if args.output:
        out = args.output.resolve()
        out.mkdir(parents=True, exist_ok=False)
        replay(args, out, pins, batches)
    else:
        with TemporaryDirectory(prefix="chomp026-") as folder:
            replay(args, Path(folder), pins, batches)


if __name__ == "__main__":
    main()
