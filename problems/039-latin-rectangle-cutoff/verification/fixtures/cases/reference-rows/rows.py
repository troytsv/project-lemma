"""Literal reference-row tests. Run with py -3 -I -B rows.py, without -O."""
from collections import Counter
from fractions import Fraction as Q
from itertools import product
from math import gcd

if not __debug__:
    raise RuntimeError("Assertions required")

half = Q(1, 2)
rho = 1 - Q(1, 8)


def fold(t):
    return 2 * abs(t - round(t))


def single_phase():
    hits = {}
    for sign in (1, -1):
        theta = Q(sign, 3)
        scores = [fold(Q(j, 5) + theta) for j in range(1, 5)]
        hits[sign] = sum(v <= half for v in scores[:2])
        full = sum(v <= half for v in scores)
        assert full == 2 and 2 * hits[sign] != full
    assert hits == {1: 0, -1: 2} and 2 * sum(hits.values()) == 4


def check(m, p, T, classes):
    # A label uses the class index, not just its image in (Z/m)^2.
    L = [b for b in product(range(m), repeat=2) if gcd(*b, m) == 1]
    star = range(1, p)
    assert sorted([*T, *(p - x for x in T)]) == list(star)
    B, C = len(L), len(classes)
    k, n = B * len(T), C * len(T)
    assert k < n and Q(k, n) == Q(B, C)
    assert Counter(classes) == Counter((((-u) % m, (-v) % m), sign)
                                       for (u, v), sign in classes)
    assert sum(sign for a, sign in classes) == 0
    tilt = rho * Q(n, k) - 1
    assert 0 < tilt < 1

    # Inverse of F(t) = t + e min(t, 1-t) on the unit interval.
    # Exhaust all slope changes and both sides of each jump, in columns.
    def reference(a, sign, x):
        e = sign * tilt

        def column(u):
            if u <= (1 + e) / 2:
                return n * u / (1 + e)
            return n * (u - e) / (1 - e)

        def score(b, s):
            return fold(Q(s, p) + Q(b[0] * a[0] + b[1] * a[1], m))

        rows = [score(b, j * x % p) for b in L for j in T]
        full = [[score(b, s) for s in star] for b in L]
        assert Counter(rows + rows) == Counter(u for grid in full for u in grid)
        Z = [column(u) for u in rows]
        previous = None
        for cut in sorted({Q(-1), Q(0), Q(n, 2), Q(n), Q(n+1), *Z}):
            t = max(Q(0), min(Q(1), cut / n))
            y = t + e * min(t, 1-t)
            expected = k * y
            if previous is not None:
                old, value = previous
                assert 0 <= expected - value <= rho * (cut - old)
            previous = cut, expected
            # Test the left limit only on the board. At an exterior cut
            # clamping to zero would otherwise include a zero-score atom.
            if cut < 0 or cut > n:
                assert sum(z <= cut for z in Z) == expected == (k if cut > n else 0)
                continue
            for inclusive in (False, True):
                hits = sum(z < cut or (inclusive and z == cut) for z in Z)
                counts = [sum(u < y or (inclusive and u == y) for u in grid)
                          for grid in full]
                assert all(abs(c - (p - 1) * y) <= 2 for c in counts)
                assert 2 * hits == sum(counts) and abs(hits - expected) <= B
        return Z

    # Identical images with identical calibrations give identical vectors.
    vectors = {(a, sign, x): reference(a, sign, x)
               for a, sign in sorted(set(classes)) for x in T}
    labels = [vectors[a, sign, x] for a, sign in classes for x in T]
    assert len(labels) == n and all(len(Z) == k for Z in labels)
    if m == 2:
        Z = labels[0]
        knot = min(Z)
        assert sum(z < knot for z in Z) == 0 and sum(z <= knot for z in Z) == 3
        assert abs(sum(z <= n for z in Z) - 1) > B  # wrong probability units
    if m == 10:
        assert 0 in labels[0] and n in labels[0]
        assert labels[0] != labels[2 * len(T)]  # same image, different F
    print(f"m={m} p={p} B={B} C={C} all {n} labels on {k} rows passed")


if __name__ == "__main__":
    single_phase()
    assert 7 * rho > 6 and 8 * rho == 7
    check(2, 5, (1, 2), [((u, v), (-1)**u) for u, v in product(range(2), repeat=2)])
    check(3, 7, (1, 5, 3), [((u, v), -1 if u*v else 1)
                           for u, v in product(range(3), repeat=2)] + [((0, 0), -1)])
    check(10, 5, (1, 2), [((u, 0), sign) for sign in (1, -1) for u in (1, 9)] * 21)
