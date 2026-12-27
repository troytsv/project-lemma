"""Compare a completed replay with its sources and test changed copies of the receipt."""

import argparse
import json
from pathlib import Path
import re
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
from audit_exact_archive import (
    EXAMPLES, FORMAL, PROBLEM, PROOF_MAP, SCRIPTS, STATEMENT, audit_receipt,
    digest, inventory, require, tests,
)


def regular(root, name):
    path = root / name
    require(path.is_file() and path.resolve() == path, f"missing or linked file: {name}")
    return path.read_bytes()


def replay_inputs(problem):
    root = problem.parents[1]
    require(problem == root / PROBLEM, "unexpected numbered problem directory")

    def read(name):
        return regular(root, name)

    raw = read(FORMAL + "proof-map.json")
    require(digest(raw) == PROOF_MAP, "wrong proof map")
    doc = json.loads(raw)
    names = ["LICENSE", ".gitattributes", STATEMENT]
    names.extend((SCRIPTS / p).as_posix() for p in doc["shared"])
    for part in ("formal", "checks"):
        for entry in (problem / part).iterdir():
            if part == "formal" and entry.name in (".lake", "__pycache__"):
                continue
            for path in [entry] if entry.is_file() else entry.rglob("*"):
                if path.is_file():
                    names.append(path.relative_to(root).as_posix())
    members = {p: digest(read(p)) for p in names}
    return members, inventory(members, read)


def examples(problem):
    """Check the printed procedure and a repeated-endpoint progression on either side."""
    home = problem / "checks"
    for name, pin in EXAMPLES.items():
        require(digest(regular(home, name)) == pin, f"changed example input: {name}")

    def run(*options, error=None):
        p = subprocess.run([sys.executable, "-I", "-B", "-X", "utf8", "four.py", *options],
                           cwd=home, capture_output=True, text=True, encoding="utf-8")
        if error:
            require(p.returncode == 2 and not p.stdout and p.stderr.splitlines()[-1] == "four.py: error: " + error,
                    f"expected rejection: {error}")
            return
        require(p.returncode == 0 and not p.stderr, "reader failed")
        return json.loads(p.stdout)

    for name, expected in [("20", [20, 41, 4, 16]), ("21", [21, 44, 4, 20]),
                           ("24", [24, 49, 4, 20]), ("73", [73, 149, 8, 68])]:
        row = run("--case", name)
        require([row[k] for k in ("n", "B", "m1", "kept")] == expected and row["square"]
                and len(row["R"]) == row["kept"], name)
    row = run("--case", "integer")
    require(row["raw"] == [[0]] and not row["square"] and row["R"] == [], "integer comparison")
    corners = [[0, 0], [1, 0], [0, 1], [1, 1]]
    with tempfile.TemporaryDirectory() as d:
        path = Path(d) / "input.json"

        def custom(fields, error=None):
            path.write_text(json.dumps(fields), encoding="utf-8")
            return run("--file", path, error=error)

        good = dict(moduli=[4, 3], S=corners, T=corners)
        row = custom(good)
        require((row["B"], row["m1"], row["R"]) == (9, 4, []), "valid neighbor")
        for side in ("S", "T"):
            custom({**good, side: corners[:-1] + [[2, 1]]},
                   f"{side} has a progression (0, 1), (2, 1), (0, 1)")
        row = custom(dict(moduli=[3, 3, 0], S=[[1, 0, 0], [0, 1, 0], [2, 0, 0], [0, 2, 0]],
                          T=[p+[i] for i in range(2) for p in corners]))
        require(row["shifts"] == 8 and row["m1"] == 0 and len(row["raw"]) == 4 and row["R"] == [],
                "eight shifts without singleton sums")
    print("PASS row examples and two progression rejections")


def check_products(folder, problem, replay, members, doc):
    verified = json.loads(regular(folder, "verified.json"))
    for key, name in (("driver", FORMAL + "replay.py"), ("inputs", FORMAL + "proof-map.json"),
                      ("statement", STATEMENT)):
        require(verified[key] == members[name], f"stale output for {name}")
    proof = doc["proof"]
    require(verified["objects"].keys() == {m + ".olean" for m in proof}, "project object names")
    require(verified["hall"].keys() == {"Finite" + ext for ext in
            (".olean", ".olean.server", ".olean.private", ".ir", ".ir.sig")}, "Hall object names")
    for key in ("hall", "objects"):
        objects = {p.name: digest(regular(folder / key, p.name))
                   for p in (folder / key).iterdir() if not p.name.endswith(".log")}
        require(objects == verified[key], f"changed {key}")
    logs = {"hall.log", "imports.log", "statement.log", "referee.log"}
    logs.update(f"objects/mod-{name}.log" for name in proof)
    logs.update(f"checks/{label}.log" for label, _ in tests())
    logs.update(f"boards/{name}.log" for name in doc["boards"])
    require(len(logs) == 150 and {p.relative_to(folder).as_posix() for p in folder.rglob("*.log")}
            == logs == verified["logs"].keys(), "log inventory")
    for name in logs:
        require(digest(regular(folder, name)) == verified["logs"][name], f"changed log: {name}")
    deps = json.loads(regular(problem, "formal/lake-manifest.json"))["packages"]
    require(len(deps) == 9 and replay[3:12] == sorted(f"Upstream {p['name']} {p['rev']}" for p in deps),
            "upstream pins")
    require(re.fullmatch(r"Lean \(version 4\.36\.0, [\w.-]+, commit "
                         r"611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9, Release\)", replay[2]), "compiler")
    for i, name in enumerate(proof, 1):
        sha = verified["objects"][name + ".olean"]
        require(re.fullmatch(rf"COMPILED {i}/95 {name} {sha} [0-9]+\.[0-9]{{3}}s", replay[13+i]),
                f"wrong compilation record: {name}")


def combine(full, replay):
    """Match the 134 direct reports to the linked reports, keeping only the latter."""
    require(len(full) == 463 and full[134].startswith("REFEREE_REVISION ") and
            full[:134] == full[-135:-1], "missing direct or linked referee reports")
    require(len(replay) == 626 and replay[110:573] == full, "referee and replay differ")
    extra = replay[:2] + replay[12:14] + [replay[109]] + replay[573:]
    require(len(extra) == 58 and all(s.startswith("PASS ") for s in extra), "missing replay checks")
    return full[134:] + extra


def controls(record, members, inputs):
    # These fixture labels are deliberately invalid as a Git revision and a ZIP digest.
    revision, archive = "fixture revision", "fixture archive"
    lines = ["REFEREE_REVISION " + revision, *record[1:], "REPLAY_SOURCE_ZIP_SHA256 " + archive]

    def verify(data):
        return audit_receipt(data, revision, archive, members, *inputs)

    require(verify(lines) == (95, 67, 1425), "valid fixture failed")
    different = lines.copy()
    different[-2] = lines[-2].rsplit(" ", 1)[0] + " 123.0s"
    require(verify(different) == (95, 67, 1425), "replay duration may vary")
    rejected = 0

    def reject(data, label):
        nonlocal rejected
        require(data != lines, f"ineffective edit: {label}")
        try:
            verify(data)
        except ValueError:
            rejected += 1
            return
        raise ValueError(f"accepted {label}")

    for i, line in enumerate(lines):
        reject(lines[:i] + lines[i+1:], f"dropped line {i+1}")
        reject(lines[:i] + [line] + lines[i:], f"duplicated line {i+1}")
        reject(lines[:i] + [line + "0"] + lines[i+1:], f"altered line {i+1}")
    for before, after in (("44 auxiliary", "0 auxiliary"), ("1423 distinct", "1425 distinct"),
                          ("combined/Alterations 2", "combined/Alterations 0"),
                          ("nine upstream pins", "seventeen upstream pins"),
                          ("LemmaPublicationGateExpected66 |", "LemmaPublicationGateExpected65 |"),
                          (PROBLEM + "/", "problems/placeholder/"), (PROOF_MAP, "0" * 64)):
        reject([s.replace(before, after) for s in lines], f"stale {before}")
    reject([s.rstrip() for s in lines], "lost spaces")
    reject(lines[:329] + [lines[-2], lines[-1]], "completion without detailed checks")
    start = next(i for i, s in enumerate(lines) if " | axioms: " in s)
    a, b = start, start + 2
    reject(lines[:a] + lines[b:b+2] + lines[b:], "duplicated theorem in place of another")
    reject(lines[:a] + lines[b:b+2] + lines[a:b] + lines[b+2:], "swapped pairs")
    for axiom in ("none", "forbidden"):
        reject(lines[:a] + [lines[a].split("axioms: ")[0] + "axioms: " + axiom] + lines[a+1:],
               f"axiom substitution {axiom}")
    print(f"PASS receipt fixture, {len(lines)} lines, {rejected} alterations rejected")


def check(args):
    problem = args.problem.resolve()
    if args.reader:
        require(not (args.output or args.log or args.hosted), "reader check takes no replay arguments")
        examples(problem)
        return
    require(args.output and args.log, "supply the replay directory and its log")
    members, inputs = replay_inputs(problem)
    folder = args.output.resolve()
    replay = args.log.read_text(encoding="utf-8").splitlines()
    full = regular(folder, "referee.log").decode("utf-8").splitlines()
    record = combine(full, replay)
    check_products(folder, problem, replay, members, inputs[0])
    if args.hosted:
        receipt, revision, sha = args.hosted
        require(re.fullmatch("[0-9a-f]{40}", revision) and re.fullmatch("[0-9a-f]{64}", sha),
                "expected full commit SHA and ZIP SHA-256")
        lines = Path(receipt).read_text(encoding="utf-8").splitlines()
        require(lines[:-1] == record, "uploaded receipt differs from the replay")
        audit_receipt(lines, revision, sha, members, *inputs)
    controls(record, members, inputs)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("output", type=Path, nargs="?", help="completed replay output directory")
    parser.add_argument("log", type=Path, nargs="?", help="stdout of the same replay")
    parser.add_argument("--problem", type=Path, default=HERE.parent, help="numbered source directory")
    parser.add_argument("--reader", action="store_true", help="run only the reader examples")
    parser.add_argument("--hosted", nargs=3, metavar=("RECEIPT", "COMMIT", "ZIP_SHA256"),
                        help="check the final combined receipt against the runner files")
    try:
        check(parser.parse_args())
    except (OSError, KeyError, ValueError) as exc:
        parser.exit(1, f"Verification failed: {exc}\n")
