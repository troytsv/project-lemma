"""Exact controls for count_window and window_from_counts, before repair."""

from fractions import Fraction as Q

if not __debug__:
    raise RuntimeError("Run the control with assertions enabled")

# Physical rows, from column 0 to column 7. Symbols 3 and 4 never move.
A = tuple(range(8))
B = (7, 6, 5, 3, 4, 2, 1, 0)
rows = A, A, B, B
n, k = len(A), len(rows)
assert all(sorted(row) == list(A) for row in rows)
rho = Q(k, n)
half = Q(1, 2)


def F(u):
    # Slopes 0, rho, 0. Hence the one-sided slope bound on every real interval.
    return rho * min(n, max(0, u))


def check(target, D, delta):
    worst = drift = 0
    for x in A:
        p = [row.index(x) for row in rows]
        z = target(x, p)
        assert len(z) == k
        drift = max(drift, *(abs(c + half - t) for c, t in zip(p, z)))

        def count(u):
            return sum(t <= u for t in z)

        # Between knots count - F is affine, and constant on the two tails.
        # Test the left limit AND the value at each knot, with full multiplicity.
        for u in {0, n, *z}:
            left = sum(t < u for t in z)
            worst = max(worst, abs(left - F(u)), abs(count(u) - F(u)))

        for a in range(n + 1):
            for b in range(a, n + 1):
                hits = sum(a <= c < b for c in p)
                padded = count(b + D) - count(a - D)
                assert hits <= padded <= rho * (b - a) + 2 * delta + 2 * rho * D
    assert (drift, worst) == (D, delta)


def pairs(x, p):
    return [2, 2, 6, 6] if p[0] <= 4 else [6, 6, 2, 2]


D = Q(5, 2)
check(pairs, D, 1)
check(lambda x, p: [0 if c == 0 else n for c in p] if x in (0, 7) else pairs(x, p),
      D, 2)
check(lambda x, p: [c + half for c in p], 0, Q(9, 4))

# Each symbol below occurs four times in its singleton window. In the first
# example paying rho*D once fails. In the midpoint example paying delta once fails.
for x in (3, 4):
    p = [row.index(x) for row in rows]
    assert p == [x] * k
    assert rho + 2 * 1 + rho * D < k
    assert rho + Q(9, 4) < k

    # Saving the half-column at both ends requires a CLOSED lower endpoint.
    # With inclusive cumulative counts, subtraction drops the lower ties.
    lo, hi = x - D + half, x + 1 + D - half
    z = pairs(x, p)
    assert sum(lo <= t <= hi for t in z) == k
    assert sum(lo < t <= hi for t in z) == (2 if x == 4 else k)
    assert sum(lo <= t < hi for t in z) == (2 if x == 3 else k)

print("PASS cuts: 3 reference arrays, 1080 windows, both limits at all knots, "
      "single-charge and endpoint negatives")
