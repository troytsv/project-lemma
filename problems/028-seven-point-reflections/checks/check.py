"""Regenerate the list, compare a second enumeration, and check all examples."""
from collections import Counter
from itertools import combinations
from math import comb
from pathlib import Path
from subprocess import run
import sys

ROOT = Path(__file__).resolve().parent
P = (0, 1, 3, 4, 9, 10, 12)
Q = (0, 1, 3, 7, 9, 10, 12)
S = (0, 1, 3, 4, 9, 11, 12)
T = (0, 3, 4, 10, 12, 13, 18)
U = (0, 2, 8, 9, 20, 22, 26)


def eligible(a):
    return len(set(a)) == 7 and all(x + z != y + y for x, y, z in combinations(sorted(a), 3))


def values(a):
    return {x + (x - y) for x in a for y in a}


def erasures(a):
    return [len(values(set(a) - {z})) for z in a]


def examples():
    # All seven-subsets of the interval, without assuming a particular diameter.
    intervals = {a for a in combinations(range(13), 7) if eligible(a)}
    assert intervals == {tuple(sorted(d*x + t for x in a))
                         for a in (P, Q, S) for d, t in ((1, 0), (-1, 12))}
    assert not any(all(x + z != 2*y for x, y, z in combinations(a, 3))
                   for a in combinations(range(13), 8))
    assert values(P) == set(range(-12, 25)) - {-11, -5, 13, 22}
    assert values(P) - values(set(P) - {1}) == {-8, -7, 1, 7, 19, 23}
    assert len(values(set(P) - {4})) == len(values(set(Q) - {7})) == 29
    assert values(U) - values(set(U) - {9}) == {2*x - 9 for x in U} | {10}
    assert not eligible(range(7)) and len(values(range(7))) == 19
    assert not eligible((0, 1, 3, 4, 9, 10, 10))
    rows = [(P, 33, [28, 27, 28, 29, 27, 28, 27]),
            (Q, 33, [27, 28, 28, 29, 29, 26, 27]),
            (S, 35, [29, 29, 30, 29, 30, 28, 27]),
            (T, 35, [30, 27, 29, 30, 29, 27, 30]),
            (U, 38, [31, 30, 32, 30, 30, 30, 31])]
    for a, score, profile in rows:
        assert eligible(a) and len(values(a)) == score and erasures(a) == profile
        for d in (2, -3, 10**40 + 1):
            image = tuple(5 + d*z for z in a)
            assert values(image) == {5 + d*t for t in values(a)}
            assert values(image) != {6 + d*t for t in values(a)}
            assert erasures(image) == profile
    for a, target, bins in [(P, 20, (0, 4, 7, 7, 3)), (Q, 19, (2, 2, 5, 9, 3))]:
        for image in (a, tuple(sorted(5 - 3*x for x in a))):
            if image[1] - image[0] < image[-1] - image[-2]:
                image = image[::-1]
            assert image[0] - image[1] == 2*(image[-2] - image[-1])
            assert (len(values(image[1:])), len(values(image[2:]))) == (27, target)
            counts = Counter(len(values(v)) for v in combinations(image, 5))
            assert tuple(counts[i] for i in range(19, 24)) == bins and sum(bins) == comb(7, 2)
    assert (len(values(P[1:])), len(values(P[2:]))) == (28, 21)
    assert len({2*x - y for x in P for y in P if x != y}) == 26
    # Deleting the column alone is a different operation.
    assert len({2*x - y for x in P for y in P if y != 1}) != erasures(P)[1]
    print("Checked the interval examples, signed images, altered rules and all erasure pairs.", flush=True)


def main():
    if not __debug__:
        raise RuntimeError("Run without -O")
    examples()
    command = [sys.executable, "-B", "-u"]
    first = run([*command, "classify.py"], cwd=ROOT, check=True, stdout=-1, text=True)
    rows = (ROOT / "shapes.txt").read_text(encoding="ascii").splitlines()
    assert first.stdout.splitlines() == rows and len(rows) == 138
    histogram = Counter((a[0], min(a[8:])) for a in (tuple(map(int, row.split())) for row in rows))
    assert histogram == {(33, 26): 1, (33, 27): 1, (34, 26): 4, (35, 26): 6,
                         (35, 27): 21, (35, 28): 2, (36, 26): 27, (36, 27): 39,
                         (36, 28): 30, (36, 29): 7}
    for script in ("verify.py", "frontier.py", "kernel.py", "build_caps.py"):
        run([*command, script], cwd=ROOT, check=True)
    print("Passed both enumerations, the score-38 exclusion, the witnesses and certificate regeneration.")


if __name__ == "__main__":
    main()
