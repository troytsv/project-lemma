"""Cold Lean check for Problem 023. Requires only the pinned Lean distribution and Python."""
import argparse
import json
import os
from pathlib import Path
import re
import subprocess
import sys
from tempfile import TemporaryDirectory
from time import perf_counter

FORMAL = Path(__file__).resolve().parent
CHECKS = FORMAL.parent / "checks"
TOOLS = FORMAL.parents[2] / "tools/skills/project-lemma-publication/scripts"
MODULES = """Physical Return Strategy Pilot Landing Sample Routes Boundary PilotGate
Cover Region RegionProof Projection Large Play Classification Gate Liveness Switch
Supplement Short Transfer SwitchPolicy HistoryGate Tempo Readiness PublicationSpec""".split()
INVENTORY = FORMAL / "theorem-contracts.json"
COMMIT = "611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9"
ALLOWED = {"Classical.choice", "Quot.sound", "propext"}


def run(args, env, source=None, reject=None):
    p = subprocess.run(args, cwd=FORMAL, env=env, input=source, stdout=subprocess.PIPE,
                       stderr=subprocess.STDOUT, encoding="utf-8")
    if reject is None:
        if p.returncode or "warning:" in p.stdout.lower():
            raise RuntimeError(f"{args[0]} failed ({p.returncode})\n{p.stdout}")
    else:
        errors = re.findall(r"^.*?:\d+:\d+: error: (.*)$", p.stdout, re.M)
        if (p.returncode != 1 or len(errors) != len(reject) or
                any(not re.fullmatch(pattern, line, re.I) for pattern, line in zip(reject, errors)) or
                re.search(r"warning:|\berror\(|timeout|unknown identifier|sorryAx", p.stdout, re.I)):
            raise RuntimeError(f"wrong response to negative test ({p.returncode})\n{p.stdout}")
    return p.stdout


def build_sources(lean, target, env):
    if set(FORMAL.rglob("*.lean")) != {FORMAL / (m + ".lean") for m in MODULES}:
        raise ValueError("module list and Lean sources differ")
    count = 0
    for module in MODULES:
        path = FORMAL / (module + ".lean")
        source = path.read_text(encoding="utf-8")
        if re.search(r"\b(sorry|admit|axiom|native_decide|unsafe|implemented_by)\b", source):
            raise ValueError(f"unsupported proof token in {module}")
        result = run([*lean, "-o", target / (module + ".olean"), path.name], env)
        reports = result.splitlines()
        if len(reports) != source.count("#print axioms"):
            raise ValueError(f"unexpected compiler output in {module}: {result}")
        for line in reports:
            match = re.fullmatch(r"'([^']+)' (?:depends on axioms: \[(.*)\]|does not depend on any axioms)", line)
            if not match or (match[2] and not set(match[2].split(", ")) <= ALLOWED):
                raise ValueError(line)
        count += len(reports)
        print(module, len(reports), flush=True)
    if count != 55:
        raise ValueError(f"expected 55 source axiom reports, found {count}")


def negatives(lean, target, env, data):
    def unique(pairs):
        result = dict(pairs)
        if len(pairs) != len(result):
            raise ValueError("duplicate control name")
        return result

    cases = json.loads((CHECKS / "negative.json").read_bytes(), object_pairs_hook=unique)
    variants = json.loads((FORMAL / "alterations.json").read_bytes(), object_pairs_hook=unique)
    if (set(cases) != {"probes"} or len(cases["probes"]) != 20 or
            set(variants) != {claim["id"] for claim in data["claims"]}):
        raise ValueError("incomplete control inventory")
    for name, body in cases["probes"].items():
        text = "import Tempo\nopen EC5\n" + body + "\n"
        kind = "false" if body.endswith("by decide +kernel") else "mismatch"
        diagnostic = (r"Tactic `decide` proved that the proposition"
                      if kind == "false" else r"(?:Application )?Type mismatch.*")
        out = run([*lean, "--stdin"], env, text, reject=[diagnostic])
        if kind == "false" and not out.rstrip().endswith("is false"):
            raise RuntimeError(f"not a kernel refutation for {name}: {out}")
        print("Rejected", name, "|", kind, flush=True)
    for claim in data["claims"]:
        name = claim["id"]
        wrong = variants[name]
        bad = dict(imports=data["imports"], claims=[dict(claim, type=wrong)])
        path = target / (name + ".json")
        path.write_text(json.dumps(bad), encoding="utf-8")
        run([sys.executable, "-I", "-X", "utf8", "-B", TOOLS / "formal_gate.py",
             path, "--", *lean], env,
            reject=[re.escape(claim["theorem"]) + " does not have the independently specified proposition",
                    "Type mismatch.*"])
        print("Rejected altered statement", name, flush=True)


def verify(executable):
    start = perf_counter()
    data = json.loads(INVENTORY.read_bytes())
    if len(data["claims"]) != 27:
        raise ValueError("expected 27 theorem contracts")
    with TemporaryDirectory(prefix="hanoi-023-") as tmp:
        target = Path(tmp).resolve()
        env = dict(os.environ, LEAN_PATH=str(target))
        version = run([executable, "--version"], env).strip()
        if ("version 4.36.0," not in version or COMMIT not in version or
                (FORMAL / "lean-toolchain").read_text().strip() != "leanprover/lean4:v4.36.0"):
            raise ValueError(f"expected the pinned Lean 4.36.0 release, found {version}")
        print(version, flush=True)
        lean = [executable, "-j1", "-DwarningAsError=true"]
        build_sources(lean, target, env)
        out = run([sys.executable, "-E", "-s", "-X", "utf8", "-B",
                   TOOLS / "referee_replay.py", INVENTORY, "--", *lean], env)
        print(out, end="", flush=True)
        if ("PASS module axiom audit | 27 modules |" not in out or
                "PASS statement contracts | 27 exact theorem types" not in out or
                out.count(" | axioms: ") != 4 * len(data["claims"])):
            raise ValueError("incomplete referee evidence")
        negatives(lean, target, env, data)
    print(f"Problem 023 verified in {perf_counter()-start:.3f} wall seconds")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lean", default="lean", help="Lean 4.36.0 executable (absolute path or on PATH)")
    verify(parser.parse_args().lean)
