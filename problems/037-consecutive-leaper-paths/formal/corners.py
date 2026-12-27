"""A legal first step of the right colour can still repeat a required square."""
from itertools import pairwise
from pathlib import Path
import sys

if not __debug__:
    raise RuntimeError("Assertions must be enabled")


def legal_steps(points):
    return (all(0 <= i < 13 and 0 <= j < 13 for i, j in points) and
            all(sorted([abs(i-k), abs(j-l)]) == [4, 5] for (i, j), (k, l) in pairwise(points)))


def main():
    root = Path(__file__).resolve().parent / "original"
    sys.path.insert(0, str(root))
    import diamond
    assert Path(diamond.__file__).resolve() == root / "diamond.py"
    # Read a concrete witness. Choose the theorem's ordered corner tips.
    path, _ = diamond.square(4, False)
    if path[1] != (8, 4):
        path.reverse()
    assert path[1] == (8, 4) and path[-2] == (4, 8)
    good = [(12, 9), *path[1:-1], (9, 12)]
    assert legal_steps(good) and len(good) == len(set(good)) == 123
    assert sum(good[0]) % 2 == sum(good[-1]) % 2 == 1
    assert sum(good[1]) % 2 == 0 and len(good[1:]) == 122
    # Reflect only the first vertical difference, leaving every other step fixed.
    changed = [(4, 9), *good[1:]]
    assert sum(changed[0]) % 2 == 1 and legal_steps(changed) and len(changed) == 123
    assert len(set(changed)) == 122 and changed.count((4, 9)) == 2
    assert (4, 9) in changed[1:-1] and (4, 1) in good[1:-1]
    print("PASS 13x13 corner: same colour and legal steps, (4,9) already internal, 122 distinct instead of 123")


if __name__ == "__main__":
    main()
