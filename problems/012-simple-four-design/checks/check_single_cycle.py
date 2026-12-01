"""Check the single-five-cycle exclusion on labelled subsets using mod-five rank."""

from itertools import combinations
from math import comb


def rref(matrix, prime):
    rows = [row.copy() for row in matrix]
    pivots = []
    for column in range(len(rows[0]) - 1):
        pivot = next((i for i in range(len(pivots), len(rows)) if rows[i][column] % prime), None)
        if pivot is None:
            continue
        rows[len(pivots)], rows[pivot] = rows[pivot], rows[len(pivots)]
        inverse = pow(rows[len(pivots)][column], -1, prime)
        row = [(entry * inverse) % prime for entry in rows[len(pivots)]]
        rows[len(pivots)] = row
        for i, previous in enumerate(rows):
            if i != len(pivots) and previous[column] % prime:
                rows[i] = [(entry - previous[column] * factor) % prime
                           for entry, factor in zip(previous, row)]
        pivots.append(column)
    return pivots, rows


def certify(v, k, strength):
    p = 5
    points = frozenset(range(v))
    moving = frozenset(range(p))
    fixed = points - moving
    subsets = [frozenset(block) for block in combinations(range(v), k)]
    unseen = set(subsets)
    all_fixed, remaining = [], []
    while unseen:
        block = min(unseen, key=sorted)
        orbit = []
        while block not in orbit:
            orbit.append(block)
            block = frozenset((i + 1) % p if i < p else i for i in block)
        unseen.difference_update(orbit)
        if orbit[0] <= fixed:
            assert len(orbit) == 1
            all_fixed.append(orbit[0])
        else:
            remaining.append(orbit)

    rows = []
    for subset in combinations(sorted(fixed), strength):
        row = frozenset(subset)
        assert all(sum(row <= block for block in orbit) % p == 0 for orbit in remaining)
        rows.append([int(row <= block) for block in all_fixed] + [6 % p])
    pivots, solved = rref(rows, p)
    assert len(pivots) == len(all_fixed)
    assert all(r[-1] == 1 for r in solved[:len(pivots)])
    assert all(not any(r) for r in solved[len(pivots):])

    lambdas = [6 * comb(v - j, strength - j) // comb(k - j, strength - j)
               for j in range(strength + 1)]
    bound = sum((-1) ** j * comb(p, j) * value for j, value in enumerate(lambdas))
    # On a block with m moving points, the alternating binomial weight dominates
    # the indicator of disjointness for strength four, and equals it at strength five.
    for block in subsets:
        m = len(block & moving)
        weight = sum((-1) ** j * comb(m, j) for j in range(strength + 1))
        assert weight >= int(m == 0)
        if strength == p:
            assert weight == int(m == 0)
    assert bound == 6 < len(all_fixed)
    return (v, k, strength, len(subsets), len(rows), len(pivots), bound)


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit("This checker requires assertions enabled.")
    print('v k t blocks fixed_rows forced_all_fixed upper_bound')
    for params in ((13, 6, 4), (14, 7, 5)):
        print(*certify(*params))
