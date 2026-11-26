"""Check concrete counterexamples to pairwise compatibility as a sufficient sample test."""

from itertools import combinations
import json
from pathlib import Path

from mixed_marked_probe import LAYOUTS


def fits(fixed, doubles, extras):
    rows = tuple(fixed) + tuple(extras)
    if len(set(rows)) != len(rows) or any(mask.bit_count() != 4 for mask in rows):
        return False
    weights = [1 + (row in doubles) for row in rows]
    loads = [sum(w for row, w in zip(rows, weights) if row >> i & 1) for i in range(15)]
    if max(loads) > 12:
        return False
    for row in rows:
        intersections = [(row & other).bit_count() for other in rows]
        if min(intersections) == 0 or sum(w * (v-1) for w, v in zip(weights, intersections)) > 8:
            return False
    used = set()
    for x, y in combinations(rows, 2):
        shared = x & y
        if shared.bit_count() != 3:
            continue
        if x in used or y in used:
            return False
        used.update((x, y))
        a, b = x ^ shared, y ^ shared
        pivots = sum(w for row, w in zip(rows, weights) if row & shared == shared)
        if max(loads[a.bit_length()-1], loads[b.bit_length()-1]) + 2*pivots > 8:
            return False
        if any(row & a and row & b for row in rows):
            return False
    return True


def main():
    four = [(212,263,537,1121,170),(170,212,537,1121,263),
            (269,534,1066,2097,195),(195,534,1066,2097,269)]
    cases = [(d, r) for d in (4,3,2) for r in (four if d == 4 else LAYOUTS[2:])]
    controls = json.loads(Path(__file__).with_name('sample-pair-controls.json').read_bytes())
    assert len(cases) == len(controls) == 16
    for (d, rows), rec in zip(cases, controls):
        chosen = rec['witness']
        doubles = rows[:4] if d == 4 else rows[2:] if d == 3 else rows[:2]
        assert d == rec['doubles'] and rows[0] == rec['first']
        assert len(chosen) == 15-d and len(set(chosen)) == len(chosen)
        assert all(fits(rows, doubles, pair) for pair in combinations(chosen, 2))
        assert not fits(rows, doubles, chosen)
    print('PASS all sixteen target-size pairwise controls fail the whole-sample constraints.')


if __name__ == '__main__':
    main()
