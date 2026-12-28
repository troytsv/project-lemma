"""Recheck finite controls with Python 3.11 or later and no external tools.

Run from any directory. The only other required inputs are the packaged
formal/LatinSpec.lean and formal/LatinOrderedLiteral.lean. The rational test
uses the minimizer definition from Project Lemma 036. It does not query Git.
Finite tests alone do not establish the asymptotic statements.
"""
import argparse
from hashlib import sha256
import json
from pathlib import Path
import subprocess
import sys

HERE = Path(__file__).resolve().parent
PIN = "63ff36ff1199955a9bb77d3161b3270920523d2b2757f8e841de6d614d1c84c8"


def read(path, expected):
    data = path.read_bytes()
    if sha256(data).hexdigest() != expected:
        raise SystemExit(f"Incorrect input digest for {path.name}")
    return data


def main():
    if not __debug__ or sys.version_info < (3, 11):
        raise SystemExit("Use Python 3.11 or later with assertions enabled")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--formal", type=Path, default=HERE.parents[1] / "formal")
    formal = parser.parse_args().formal.resolve(strict=True)
    plan = json.loads(read(HERE / "index.json", PIN))
    for name, pin in plan["formal"].items():
        read(formal / name, pin)
    for name, pin in plan["inputs"].items():
        read(HERE / name, pin)
    tests = plan["tests"]
    if len(tests) != 23 or len({t["name"] for t in tests}) != 23:
        raise SystemExit("Incomplete test inventory")
    for test in tests:
        label = test["name"]
        command = [sys.executable, "-I", "-B", "-X", "utf8", str(HERE / test["script"])]
        if test.get("formal"):
            command.append(str(formal / test["formal"]))
        result = subprocess.run(command, cwd=HERE, stdin=subprocess.DEVNULL,
                                stdout=subprocess.PIPE, stderr=subprocess.PIPE)
        if result.returncode or result.stderr:
            raise SystemExit(f"{label} failed ({result.returncode})\n" +
                             result.stderr.decode("utf8", errors="replace"))
        text = result.stdout.decode("utf8").replace("\r\n", "\n")
        if test["mode"] == "json":
            text = json.dumps(json.loads(text), sort_keys=True, allow_nan=False)
        actual = sha256(text.encode("utf8")).hexdigest()
        if actual != test["output"]:
            raise SystemExit(f"Changed output for {label}. Received SHA-256 {actual}")
        print("PASS", label, actual, flush=True)
    print("PASS 23 finite controls")


if __name__ == "__main__":
    main()
