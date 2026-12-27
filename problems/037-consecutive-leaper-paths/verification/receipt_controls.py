"""Validate a completed leaper replay and test altered receipt lines in memory."""

import argparse
import json
from pathlib import Path
import re
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
from audit_exact_archive import (
    FORMAL, PROBLEM, SCRIPTS, SHARED, STATEMENT, WRONG, audit_receipt, digest,
    fingerprint, inventory, require,
)


def replay_inputs(problem):
    root = problem.resolve().parents[1]
    require((root / PROBLEM).resolve() == problem.resolve(), "unexpected problem directory")

    def read(name):
        return (root / name).read_bytes()

    doc = json.loads(read(FORMAL + "proof-map.json"))
    require(fingerprint(doc["shared"]) == SHARED, "unexpected shared scripts")
    names = ["LICENSE", STATEMENT]
    names.extend((SCRIPTS / p).as_posix() for p in doc["shared"])
    for entry in (problem / "formal").iterdir():
        if entry.name not in (".lake", "__pycache__"):
            for path in [entry] if entry.is_file() else entry.rglob("*"):
                if path.is_file():
                    names.append(path.relative_to(root).as_posix())
    members = {p: digest(read(p)) for p in names}
    return members, inventory(members, read), doc["proof"]


def check_products(folder, members, replay, order, boards):
    verified = json.loads((folder / "verified.json").read_bytes())
    for field, path in (("driver", FORMAL + "replay.py"), ("inputMap", FORMAL + "proof-map.json"),
                        ("statement", STATEMENT)):
        require(verified[field] == members[path], f"stale output for {path}")

    def check_log(file, sha, *, diagnostics=False):
        data = (folder / file).read_bytes().replace(b"\r\n", b"\n")
        # The 80 Lean messages are exact lines. A final newline is optional.
        if diagnostics and not data.endswith(b"\n"):
            data += b"\n"
        require(digest(data) == sha, f"unexpected {file}")

    for name, sha in boards:
        check_log(f"example-{name}.log", sha)
    check_log("Wrong.lean", WRONG)
    check_log("wrong.log", "a55bb2c16a191dcb453fc93955872f6d5c6a887ac0bdcb25ac165e8e63820da8",
              diagnostics=True)
    objects = verified["objects"]
    parts = (".olean", ".olean.private", ".olean.server", ".ir", ".ir.sig")
    require(objects.keys() == {name + part for name in order for part in parts}, "wrong object inventory")
    compiled = [row for row in replay if row.startswith("COMPILED ")]
    require(len(compiled) == 228, "expected all compilation records")
    for i, (name, row) in enumerate(zip(order, compiled, strict=True), 1):
        sha = objects[name + ".olean"]
        require(re.fullmatch(r"[0-9a-f]{64}", sha) and
                re.fullmatch(rf"COMPILED {i}/228 {name} {sha} [0-9]+\.[0-9]{{3}}s", row),
                f"wrong compilation record for {name}")


def combine(full, replay):
    """Construct the part of the hosted record before the source ZIP digest."""
    require(len(full) == 781 and full[160].startswith("REFEREE_REVISION ") and
            full[:160] == full[-161:-1], "missing direct or linked referee reports")
    require(replay.count(full[160]) == 1, "expected one referee header")
    start = replay.index(full[160]) - 160
    require(start >= 0 and replay[start:start+len(full)] == full, "referee and replay differ")
    extra = [row for row in replay[:start] + replay[start+len(full):] if row.startswith("PASS ")]
    require(len(extra) == 24 and replay[-1] == extra[-1], "missing completion or duplicate verdict")
    return full[160:] + extra


def controls(record, members, inputs):
    # These labels deliberately cannot identify a commit or an archive.
    revision, archive = "fixture revision", "fixture archive"
    lines = ["REFEREE_REVISION " + revision, *record[1:], "REPLAY_SOURCE_ZIP_SHA256 " + archive]

    def verify(data):
        return audit_receipt(data, revision, archive, members, *inputs)

    require(verify(lines) == (228, 80, 8706), "valid fixture failed")
    other = lines.copy()
    other[-2] = lines[-2].rsplit(" ", 1)[0] + " 123.0s"
    require(verify(other) == (228, 80, 8706), "replay duration may vary")
    rejected = 0

    def reject(data, label):
        nonlocal rejected
        try:
            verify(data)
        except ValueError:
            rejected += 1
            return
        raise ValueError(f"accepted {label}")

    for i, row in enumerate(lines):
        reject(lines[:i] + lines[i+1:], f"dropped line {i+1}")
        reject(lines[:i] + [row] + lines[i:], f"duplicated line {i+1}")
        reject(lines[:i] + [row + "0"] + lines[i+1:], f"altered line {i+1}")

    reject(lines[:621] + ["PASS 228 modules | 80 claims | 80 changes", lines[-1]], "summary alone")
    for before, after in (("80 exact named", "40 exact named"), ("7840 reachable", "2835 reachable"),
                          ("LemmaPublicationGateExpected79 |", "LemmaPublicationGateExpected39 |"),
                          (PROBLEM + "/", "problems/placeholder/"),
                          (members[FORMAL + "proof-map.json"], "0" * 64)):
        reject([s.replace(before, after) for s in lines], f"stale {before}")

    def index(prefix):
        return next(i for i, s in enumerate(lines) if s.startswith(prefix))

    for left, right, delimiter in (("MODULE Arc ", "MODULE GemArc ", "sha256="),
                                   ("REFEREE_MODULE Arc ", "REFEREE_MODULE GemArc ", " "),
                                   ("PASS board control rows ", "PASS board control squares ", " ")):
        i, j = index(left), index(right)
        changed = lines.copy()
        for a, b in ((i, j), (j, i)):
            changed[a] = lines[a].rsplit(delimiter, 1)[0] + delimiter + lines[b].rsplit(delimiter, 1)[1]
        reject(changed, f"exchanged {left}and {right}")
    i, j = index("trace-ring | "), index("absolute-table | ")
    for a, b in ((i, j), (j, i)):
        reject(lines[:a] + lines[b:b+2] + lines[a+2:], "missing theorem replaced by duplicate")
    reject(lines[:i] + lines[j:j+2] + lines[i+2:j] + lines[i:i+2] + lines[j+2:], "swapped claims")
    for axiom in ("none", "forbidden"):
        reject(lines[:j] + [lines[j].split("axioms: ")[0] + "axioms: " + axiom] + lines[j+1:],
               f"axiom substitution {axiom}")
    print(f"PASS local receipt fixture, {len(lines)} lines, {rejected} alterations rejected")


def check(args):
    problem = args.problem.resolve()
    members, inputs, order = replay_inputs(problem)
    replay = args.log.read_text(encoding="utf-8").splitlines()
    full = (args.output / "referee.log").read_text(encoding="utf-8").splitlines()
    check_products(args.output, members, replay, order, inputs[2])
    record = combine(full, replay)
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
    parser.add_argument("output", type=Path, help="completed replay output directory")
    parser.add_argument("log", type=Path, help="stdout of the same replay")
    parser.add_argument("--problem", type=Path, default=HERE.parent, help="source problem directory")
    parser.add_argument("--hosted", nargs=3, metavar=("RECEIPT", "COMMIT", "ZIP_SHA256"),
                        help="also check the final combined receipt against the runner files")
    check(parser.parse_args())
