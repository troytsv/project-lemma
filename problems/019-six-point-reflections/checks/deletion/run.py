"""Replay independent comparisons and evaluate the deletion witnesses on actual sets."""
import json
from itertools import combinations, product
from pathlib import Path
import shutil
import subprocess
import sys
from tempfile import TemporaryDirectory

from chart_e import literal, verify_chart_e

HERE = Path(__file__).resolve().parent
FORMAL = HERE.parents[1] / "formal"


def load(path):
    return json.loads(path.read_bytes())


def mathematical(path):
    value = load(path)
    if isinstance(value, dict):
        value.pop("cpu_seconds", None)
    return value


def command(directory, *args):
    return subprocess.run(
        [sys.executable, "-B", *args], cwd=directory,
        stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True,
    )


def positive(directory, *args):
    result = command(directory, *args)
    if result.returncode:
        raise RuntimeError(result.stdout)


def verify_lean_data(data):
    def read(name):
        return (FORMAL / (name + ".lean")).read_text(encoding="utf8")

    def lists(obj):
        return json.loads(json.dumps(obj))

    def check_params(branches, document):
        for _, entries in branches:
            for key, *params in entries:
                assert params == document["params"][key]
        assert [[entry[0] for entry in branch] for _, branch in branches] == document["keys"]

    for chart in "ABC":
        cert = load(data / "ABC" / (chart + ".json"))
        text = read("Check" + chart)
        assert lists(literal(text, "T")) == cert["coords"]
        assert literal(text, "rows") == cert["lists"]
        rejects = literal(text, "reasons")
        assert lists(rejects[:2]) == [cert["invalid"], cert["triples"]]
        cuts = [literal(text, "firstCut"), *literal(text, "secondCuts")]
        assert [dict(v=v, skip=skip, lines=lists(lines)) for v, skip, lines in cuts] == cert["cuts"]
        branches = literal(text, "branches")
        assert [which for which, _ in branches] == cert["choices"]
        check_params(branches, cert)

    cert = load(data / "D" / "D.json")
    text = read("DTable")
    assert lists(literal(text, "T")) == cert["coords"]
    assert literal(read("DLists"), "rowsD") == cert["lists"]
    assert lists(literal(text, "C")[0]) == cert["invalid"]
    assert lists(literal(text, "firstD")[2]) == cert["first"]
    assert lists(literal(text, "secondD")[2]) == cert["second"]
    check_params(literal(text, "branchesD"), cert)


def verify_comparison():
    data = HERE / "comparison"
    verify_lean_data(data)
    with TemporaryDirectory() as temp:
        work = Path(temp)
        for group, commands in (
            ("ABC", [("check.py", chart) for chart in "ABC"] + [("coincidences.py",)]),
            ("D", [("derive.py",), ("refine.py",)]),
        ):
            shutil.copytree(data / group, work / group)
            replay = work / (group + "-replay")
            replay.mkdir()
            for path in (data / replay.name).glob("*.py"):
                shutil.copyfile(path, replay / path.name)
            for args in commands:
                positive(replay, *args)
            for path in (data / replay.name).glob("*.json"):
                assert mathematical(path) == mathematical(replay / path.name), path.name
            print(f"Independent comparison {group} reproduced all saved mathematical records.")

        for chart in "ABC":
            path = work / "ABC" / (chart + ".json")
            altered = load(path)
            keys = altered["keys"]
            keys[0][0] = (keys[0][0] + 1) % len(altered["params"])
            path.write_text(json.dumps(altered), encoding="utf8")
            result = command(work / "ABC-replay", "check.py", chart)
            assert result.returncode and "unfaithful parameters or sign" in result.stdout, result.stdout

        path = work / "D" / "D.json"
        altered = load(path)
        altered["params"][0][0] += 1  # Change the translation without changing the coordinates.
        path.write_text(json.dumps(altered), encoding="utf8")
        result = command(work / "D-replay", "refine.py")
        assert result.returncode and "incorrect common translation" in result.stdout, result.stdout



def physical(labels, p):
    points = tuple(a % p if p else a for a in labels)
    if len(set(points)) != 6:
        return None
    def reflect(a, b):
        return (2 * a - b) % p if p else 2 * a - b

    if any(a != b and reflect(a, b) in points for a, b in product(points, repeat=2)):
        return None
    all_values = {reflect(a, b) for a, b in product(points, repeat=2)}
    deletions = tuple(len({reflect(a, b) for a, b in product(points, repeat=2)
                           if omitted not in (a, b)}) for omitted in points)
    return len(all_values), deletions


def verify_witnesses():
    assert physical([14, 17, 26, 19, 25, 0], 37) == (27, (21, 21, 22, 23, 21, 22))
    assert physical([0, 3, 12, 5, 11, 25], 43) == (28, (22,) * 6)
    assert physical([0, 1, 2, 5, 11, 25], 43) is None
    assert physical([0, 1, 3, 7, 9, 12], 0) == (26, (20, 21, 22, 21, 22, 19))
    for p in (2, 3, 5, 7, 11, 13, 17, 19, 23):
        admissible = 0
        # Every six-set over a prime field has a translate and dilation containing 0,1.
        for tail in combinations(range(2, p), 4):
            outcome = physical((0, 1, *tail), p)
            if outcome is None:
                continue
            admissible += 1
            original, erased = outcome
            assert original > 27 or min(erased) <= 21, (p, tail, outcome)
        assert bool(admissible) == (p in (19, 23))
    print("Matched both sharp modular witnesses, rejected the changed label, and checked primes below 29.")


def main():
    if not __debug__:
        raise SystemExit("Run with assertions enabled.")
    verify_witnesses()
    verify_chart_e(FORMAL, physical)
    verify_comparison()
    print("Altered crossing keys and parameters were rejected.")


if __name__ == "__main__":
    main()
