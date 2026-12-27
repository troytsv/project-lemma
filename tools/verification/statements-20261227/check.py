"""Supplementary proof-to-statement checks. Python 3.10+, git and pinned Lean dependencies."""
import argparse
from graphlib import TopologicalSorter
from hashlib import sha256
import json
import os
from pathlib import Path
import re
import subprocess
import time

HERE = Path(__file__).resolve().parent
PINS = json.loads((HERE / "pins.json").read_bytes())


def require(ok, message):
    if not ok:
        raise ValueError(message)


def digest(data):
    return sha256(data).hexdigest()


def git(repo, *args):
    return subprocess.check_output(["git", "-C", repo, *args], timeout=60,
                                   env=dict(os.environ, GIT_OPTIONAL_LOCKS="0",
                                            GIT_NO_LAZY_FETCH="1", GIT_TERMINAL_PROMPT="0"))


def sources(pin, source, repo):
    root = pin["root"]
    prefix = root + "/formal/"
    if repo:
        rev = pin["proof"]
        names = git(repo, "ls-tree", "-r", "--name-only", rev, "--", prefix).decode().splitlines()
        names = [p for p in names if p.endswith(".lean")]
        read = lambda name: git(repo, "cat-file", "blob", rev + ":" + name)
    else:
        names = [p.relative_to(source).as_posix() for p in (source / prefix).glob("*.lean")]
        read = lambda name: (source / name).read_bytes()
    require(len(names) == pin["modules"], "wrong Lean module count")
    contract = prefix + "theorem-contracts.json"
    files = {s: read(s) for s in names + [root + "/Statement.lean", contract]}
    index = "".join(f"{digest(files[k])}  {k}\n" for k in sorted(files))
    require(digest(index.encode()) == pin["source_sha256"], "source inventory differs")
    require(digest(files[contract]) == pin["contracts_sha256"], "contract inventory differs")
    claims = json.loads(files.pop(contract))
    modules = {Path(k).stem: b for k, b in files.items()}
    require(len(modules) == len(files), "duplicate module")
    return modules, claims


def runtime(lean, packages, work):
    env = {k: v for k, v in os.environ.items() if not k.startswith(("LEAN", "LAKE", "ELAN"))}
    version = subprocess.check_output([lean, "--version"], cwd=work, env=env, timeout=30).decode().strip()
    require(f"version {PINS['lean']}," in version and PINS["commit"] in version, version)
    print(version, flush=True)
    paths = [work]
    for name, rev in PINS["packages"].items():
        pkg = packages / name
        require(git(pkg, "rev-parse", "HEAD").decode().strip() == rev, f"wrong revision of {name}")
        if name != "Cli":
            root = pkg / ".lake/build/lib/lean"
            require(root.is_dir(), f"build or fetch the pinned library {name} first")
            paths.append(root)
    env.update(LEAN_PATH=os.pathsep.join(map(str, paths)), LEAN_NUM_THREADS="1")
    return env


def invoke(lean, env, work, name, *flags):
    start = time.monotonic()
    proc = subprocess.run([lean, "-j1", "-DElab.async=false", "-DwarningAsError=true",
                           *flags, name + ".lean"], cwd=work, env=env, capture_output=True,
                          timeout=900, stdin=subprocess.DEVNULL)
    (work / (name + ".log")).write_bytes(proc.stdout + proc.stderr)
    print(f"{name} exit {proc.returncode} in {time.monotonic()-start:.2f}s", flush=True)
    return proc


def build(lean, env, work, modules):
    graph = TopologicalSorter()
    for name, data in sorted(modules.items()):
        (work / (name + ".lean")).write_bytes(data)
        imports = re.findall(r"^import (\S+)", data.decode(), re.M)
        graph.add(name, *(x for x in imports if x in modules))
    for name in graph.static_order():
        obj = name + ".olean"
        proc = invoke(lean, env, work, name, "-o", obj)
        require(proc.returncode == 0 and (work / obj).is_file(), f"build failed, see {name}.log")

def sheet(claims, imports, edits, change):
    lines = ["import Lean", "import Statement", *("import " + x for x in imports),
             "set_option warningAsError true"]
    expected = {}
    for i, claim in enumerate(claims):
        key, proof, prop = (claim[k] for k in ("id", "theorem", "type"))
        old, new, *alias = edits[key]
        base = alias[0] if alias else prop
        require(len(alias) <= 1 and old != new and base.count(old) == 1, f"bad edit for {key}")
        changed = base.replace(old, new)
        ref = "RefereeStatement.claim_" + key.replace("-", "_")
        lines += [
            f"-- {key}",
            f"def Contract{i} : Prop := ({prop})",
            f"def Original{i} : Prop := ({base})",
            f"def Changed{i} : Prop := ({changed})",
            "run_cmd Lean.Elab.Command.liftTermElabM do",
            f"  let .thmInfo thm ← Lean.getConstInfo ``{proof}",
            f'    | throwError "expected named theorem {proof}"',
            f"  for (n, want) in [(``{ref}, true), (``Contract{i}, true),",
            f"                    (``Original{i}, true), (``Changed{i}, false)] do",
            "    let .defnInfo d ← Lean.getConstInfo n",
            '      | throwError "expected a proposition definition"',
            "    let .ok same := Lean.Kernel.isDefEq (← Lean.getEnv) {} thm.type d.value",
            f'      | throwError "kernel comparison failed for {key}"',
            f'    unless same == want do throwError "unexpected comparison for {key}"',
            f"example : {ref} := @{proof}",
            f"example : Contract{i} := @{proof}",
        ]
        target = ("Changed" if change else "Original") + str(i)
        # Use NearDesign's own depth for these two closed predicates on both sides.
        if proof in {"NearDesign13.sixPoints", "NearDesign13.tripleCounts"}:
            lines.append("set_option maxRecDepth 50000 in")
        # Keep the common membership function folded while comparing the two host lists.
        # This affects only the final elaboration, after the unrestricted kernel comparisons.
        hosts = proof == "Design13.HostParity.even_cyclic_hosts"
        if hosts:
            lines += ["section", "attribute [local irreducible] List.elem"]
        lines.append(f"example : {target} := @{proof}")
        expected[len(lines)] = (key, proof, target)
        if hosts:
            lines.append("end")
    return ("\n".join(lines) + "\n").encode(), expected


def diagnostics(proc, name, expected):
    require(proc.returncode == 1 and not proc.stderr, f"unexpected termination in {name}")
    messages = [json.loads(line) for line in proc.stdout.decode().splitlines()]
    require(len(messages) == len(expected), f"unexpected diagnostic count in {name}")
    seen = set()
    for msg in messages:
        line = msg["pos"]["line"]
        require(msg["severity"] == "error" and line in expected and line not in seen,
                f"misplaced error in {name} at {line}")
        key, proof, target = expected[line]
        text = msg["data"].strip()
        col = len(f"example : {target} := ")
        require(Path(msg["fileName"]).name == name + ".lean" and msg["pos"]["column"] == col
                and msg["endPos"] == {"line": line, "column": col+1+len(proof)}
                and re.match(r"Type mismatch\n  @?" + re.escape(proof) + r"\nhas type\n", text) and
                text.endswith("but is expected to have type\n  " + target),
                f"unexpected diagnostic for {key} in {name}")
        seen.add(line)
    require(seen == set(expected), f"missing diagnostics in {name}")


def audit(n, lean, env, work, contracts):
    edits = json.loads((HERE / "changes.json").read_bytes())[n]
    groups = PINS["papers"][n]["groups"]
    claims = contracts["claims"]
    require([c["id"] for c in claims] == list(edits) and len(edits) == sum(groups),
            "missing or unexpected controls")
    start = 0
    for number, size in enumerate(groups, 1):
        group = claims[start:start+size]
        for change in (False, True):
            name = ("Altered" if change else "Baseline") + str(number)
            source, expected = sheet(group, contracts["imports"], edits, change)
            (work / (name + ".lean")).write_bytes(source)
            proc = invoke(lean, env, work, name, "--json")
            if change:
                diagnostics(proc, name, expected)
            else:
                require(proc.returncode == 0 and not proc.stdout and not proc.stderr,
                        f"baseline failed, see {name}.log")
        for claim in group:
            print(f"PASS {n} {claim['id']} | {claim['theorem']} | original matched, change rejected",
                  flush=True)
        start += size
    print(f"PASS {n} {len(claims)} original statements and {len(edits)} changed types", flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("paper", choices=PINS["papers"])
    src = parser.add_mutually_exclusive_group(required=True)
    src.add_argument("--source", type=Path, help="extracted release root containing problems/")
    src.add_argument("--repo", type=Path, help="local git repository containing the pinned revision")
    parser.add_argument("--packages", type=Path, required=True, help="pinned .lake/packages directory")
    parser.add_argument("--lean", type=Path, required=True, help="path to the pinned Lean executable")
    parser.add_argument("--work", type=Path, required=True, help="new directory for sources and logs")
    a = parser.parse_args()
    pin = PINS["papers"][a.paper]
    print(a.paper, pin["proof"], flush=True)
    work, lean = a.work.resolve(), a.lean.resolve(strict=True)
    modules, contracts = sources(pin, a.source, a.repo)
    work.mkdir(parents=True)
    env = runtime(lean, a.packages.resolve(), work)
    build(lean, env, work, modules)
    audit(a.paper, lean, env, work, contracts)


if __name__ == "__main__":
    main()
