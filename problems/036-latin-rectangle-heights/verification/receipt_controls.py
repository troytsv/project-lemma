"""Exercise the receipt format in memory using a completed replay and its stdout.

The fixture labels cannot identify a Git commit or a release archive.
"""

import argparse
import json
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
from audit_exact_archive import (
    FORMAL, MAP, PROBLEM, SCRIPTS, STATEMENT, audit_receipt, digest, inventory, require,
)


def check(folder, log, problem):
    root = problem.resolve().parents[1]
    require((root / PROBLEM).resolve() == problem.resolve(), "unexpected problem directory")

    def read(name):
        return (root / name).read_bytes()

    raw = read(FORMAL + "proof-map.json")
    require(digest(raw) == MAP, "wrong replay input map")
    doc = json.loads(raw)
    names = ["LICENSE", STATEMENT]
    names.extend((SCRIPTS / p).as_posix() for p in doc["shared"])
    names.extend(FORMAL + p.name for p in (problem / "formal").iterdir() if p.is_file())
    members = {name: digest(read(name)) for name in names}
    inputs = inventory(members, read)
    verified = json.loads((folder / "verified.json").read_bytes())
    for field, name in (("driver", FORMAL + "replay.py"), ("inputMap", FORMAL + "proof-map.json"),
                        ("statement", STATEMENT)):
        require(verified[field] == members[name], f"stale replay output for {name}")
    for name, sha in doc["known"].items():
        raw = (folder / name).read_bytes().replace(b"\r\n", b"\n")
        require(digest(raw) == sha, f"wrong regression input or output: {name}")

    full = (folder / "referee.log").read_text(encoding="utf-8").splitlines()
    replay = log.read_text(encoding="utf-8").splitlines()
    require(len(full) == 765 and full[274].startswith("REFEREE_REVISION ") and
            full[:274] == full[-275:-1], "missing direct or linked referee reports")
    require(replay.count(full[274]) == 1, "expected one referee header in replay")
    start = replay.index(full[274]) - 274
    require(replay[start:start+len(full)] == full, "referee and replay differ")
    # The shared referee records only the second block. The workflow appends
    # all replay PASS lines except the two already recorded by that referee.
    extra = [s for s in replay if s.startswith("PASS ") and not
             s.startswith(("PASS module axiom audit | ", "PASS statement contracts | "))]
    revision, archive = "fixture revision", "fixture archive"
    lines = ["REFEREE_REVISION " + revision, *full[275:], *extra, "REPLAY_SOURCE_ZIP_SHA256 " + archive]

    def verify(data):
        return audit_receipt(data, revision, archive, members, *inputs)

    require(verify(lines) == (106, 137, 1274), "valid fixture failed")
    other_time = lines.copy()
    other_time[-2] = lines[-2].rsplit(" ", 1)[0] + " 123.0s"
    require(verify(other_time) == (106, 137, 1274), "replay duration may vary")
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

    # A complete referee record can precede a failed example test. A single
    # aggregate verdict from another workflow cannot certify the missing checks.
    verdict = "PASS Latin rectangles | 106 modules | 137 contracts | 304 rejections"
    reject(lines[:491] + [verdict, lines[-1]], "aggregate verdict alone")
    reject(lines[:-3] + [verdict, *lines[-2:]], "aggregate verdict replacing the last example")
    old_map = "810a2355b9bdb59271f5d294a6ceffbfc20577dd4593a8a23d39ae183ae45c96"
    stale = lines.copy()
    stale[491] = stale[491].replace(verified["inputMap"], old_map)
    reject(stale, "transplanted completion on an earlier proof map")
    moved = lines.copy()
    i = next(i for i, row in enumerate(lines) if row.startswith("PASS local dependencies "))
    moved[i] = lines[i].replace("740", "739", 1).replace("boundary': 739", "boundary': 740")
    reject(moved, "swapped route sizes")
    for old, new in (("256 full", "304 full"), ("39 term", "48 term"), ("9 controlled-only", "48 controlled-only"),
                     ("124 full overlaps", "0 full overlaps"), ("25 positive neighbors", "0 positive neighbors"),
                     ("moving_height': 234", "moving_height': 231")):
        reject([s.replace(old, new) for s in lines], f"incorrect {old}")
    # Preserve all counts while losing or exchanging the last two claims.
    i = next(i for i, row in enumerate(lines) if row.startswith("median-fixed-height | LatinLimit.fixed_twelfth |"))
    j = next(j for j, row in enumerate(lines) if row.startswith("strip-assignment | LatinGrid.Strip.assignment |"))
    for a, b in ((i, j), (j, i)):
        reject(lines[:a] + lines[b:b+2] + lines[a+2:], "missing claim replaced by a duplicate")
    reject(lines[:i] + lines[j:j+2] + lines[i:i+2] + lines[j+2:], "swapped median and assignment claims")
    reject([s.replace("twelfth': 118", "twelfth': 257").replace("assignment': 257", "assignment': 118")
            for s in lines], "swapped median and assignment closures")
    i = next(i for i, row in enumerate(lines) if " | axioms: " in row)
    reject(lines[:i] + lines[i+2:i+4] + lines[i:i+2] + lines[i+4:], "swapped claims")
    reject([s.replace("LemmaPublicationGateExpected0 |", "LemmaPublicationGateExpected1 |") for s in lines],
           "substituted linked name")
    swapped = lines.copy()
    i = next(i for i, row in enumerate(lines) if row.startswith("REFEREE_MODULE "))
    j = next(j for j, row in enumerate(lines) if row.startswith("REFEREE_MODULE ") and
             row.split()[-1] != lines[i].split()[-1])
    for a, b in ((i, j), (j, i)):
        swapped[a] = lines[a].rsplit(" ", 1)[0] + " " + lines[b].split()[-1]
    reject(swapped, "per-module counts swapped at fixed total")
    i = next(i for i, row in enumerate(lines) if row.endswith(", propext"))
    for axiom in ("none", "forbidden"):
        reject(lines[:i] + [lines[i].split("axioms: ")[0] + "axioms: " + axiom] + lines[i+1:],
               f"axiom substitution {axiom}")
    print(f"PASS local receipt fixture, {len(lines)} lines, {rejected} alterations rejected")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("output", type=Path, help="completed replay output directory")
    parser.add_argument("log", type=Path, help="stdout of the same replay")
    parser.add_argument("--problem", type=Path, default=HERE.parent, help="source problem directory")
    args = parser.parse_args()
    check(args.output, args.log, args.problem)
