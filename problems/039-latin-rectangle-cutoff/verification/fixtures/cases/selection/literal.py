"""Literal finite checks for the cutoff estimates and LatinSpec.lean.

No construction or estimate in (14) is verified by this script.
"""

from fractions import Fraction as Q
from itertools import combinations, product
from math import gcd


def atan_partial(x, count):
    return sum((-1) ** j * x ** (2 * j + 1) / (2 * j + 1)
               for j in range(count))


def endpoint_bounds():
    # Machin's identity: tan(4 atan(1/5))=120/119, and subtracting
    # atan(1/239) gives tangent 1 at an angle in (0, pi/2).
    # Even partial sums underestimate atan(x); odd ones overestimate.
    x, y = Q(1, 5), Q(1, 239)
    low = 16 * atan_partial(x, 8) - 4 * atan_partial(y, 9)
    high = 16 * atan_partial(x, 9) - 4 * atan_partial(y, 8)
    pi_low, pi_high = Q(333, 106), Q(355, 113)
    assert pi_low < low < high < pi_high
    return 6 / pi_high**2, 6 / pi_low**2


def neg(a, m):
    return tuple(-x % m for x in a)


def transversal(t, p):
    return all((x in t) != (-x % p in t) for x in range(1, p)) and 0 not in t


def cyclic_positions(k, n):
    return [tuple((x + i) % n for x in range(n)) for i in range(k)]


def is_latin(positions):
    k, n = len(positions), len(positions[0])
    return all(set(row) == set(range(n)) for row in positions) and all(
        len({row[x] for row in positions}) == k for x in range(n)
    )


def imbalance(positions):
    assert is_latin(positions)
    k, n = len(positions), len(positions[0])
    center = Q(k * (n + 1), 3)
    return sum(abs(sum(abs(row[x] - row[y]) for row in positions) - center)
               for x, y in combinations(range(n), 2))


def cyclic_gap_sum(k, n):
    # For gap g, a shift wrapping exactly the second symbol contributes n-g
    # in place of g. The qualifying shifts are [n-x-g,n-x) intersect [0,k).
    center = Q(k * (n + 1), 3)
    total = Q(0)
    for gap in range(1, n):
        for x in range(n - gap):
            wraps = max(0, min(k, n - x) - max(0, n - x - gap))
            total += abs(k * gap + wraps * (n - 2 * gap) - center)
    return total


def main():
    m, p = 6, 5
    h = set(product(range(m), repeat=2))
    primitive = {b for b in h if gcd(m, *b) == 1}
    t = {1, 2}
    assert transversal(t, p) and not transversal({1, 4}, p)
    rows = set(product(primitive, t))
    b, r, d = len(primitive), len(h), p - 1
    assert (b, r, d, len(rows)) == (24, 36, 4, 48)
    assert {a for a in h if neg(a, m) == a} == {(0, 0), (0, 3), (3, 0), (3, 3)}

    # At a=(2,0), reconstruct Physical.genuine_six by actual dot residues.
    def beta_sum(residues):
        phases = [Q(2 * x % m, m) for x, _ in residues]
        return sum(s**2 - s + Q(1, 6) for s in phases)

    assert beta_sum(primitive) == 0 and beta_sum(h) == Q(2, 3)

    first_pair = {(1, 0), (5, 0)}
    second_pair = {(0, 1), (0, 5)}
    copies = (set(), first_pair | {(0, 0)}, first_pair | second_pair)
    assert {neg(a, m) for a in first_pair | {(0, 1)}} != first_pair | {(0, 1)}
    for copy, expected in zip(copies, ((36, 72, 0), (39, 78, Q(40, 507)),
                                      (40, 80, Q(1, 10)))):
        assert {neg(a, m) for a in copy} == copy
        classes = {(0, a) for a in h} | {(1, a) for a in copy}
        labels = set(product(classes, t))
        c, n = len(classes), len(labels)
        support = weight = same_image_cross = 0
        for (i, a), (j, a_prime) in product(classes, repeat=2):
            equal = a == a_prime
            opposite = a == neg(a_prime, m)
            # Numerator of (13), keeping negation within its own copy.
            numerator = equal + opposite - (i == j and equal) - (i == j and opposite)
            assert 0 <= numerator <= 2
            support += numerator != 0
            weight += numerator
            same_image_cross += i != j and equal
        extra = len(copy)
        assert support <= 4 * extra
        assert (weight, same_image_cross) == (4 * extra, 2 * extra)
        # Arithmetic of (14) with its coarse support bound, conditional on
        # all other errors tending to zero at fixed m and fixed C.
        bound = Q(len(rows), 2) * (
            Q(4 * extra, c**2) * Q(2, 3 * d)
            + Q(same_image_cross * len(t), n**2)
        )
        assert (c, n, bound) == expected
        assert bound == Q(5 * b * extra, 3 * c**2) <= Q(5 * extra, 3 * r)

    alpha_low, alpha_high = endpoint_bounds()
    assert 39 < b / alpha_high < b / alpha_low < 40
    assert Q(b, 40) < alpha_low < alpha_high < Q(b, 39)
    assert Q(b, r) == Q(2, 3) and len(rows) * 3 == 72 * 2
    restriction = h - {(0, 0)}
    assert {neg(a, m) for a in restriction} == restriction
    assert Q(len(rows), len(set(product(restriction, t)))) == Q(24, 35)

    # At m=3,p=5,D=0 the formal constant is zero, yet all 153
    # distances are integers and the center has fractional part 1/3.
    b3 = len([(x,y) for x in range(3) for y in range(3) if gcd(x,y,3) == 1])
    assert b3 == 8
    def dimensions(p):return b3*((p-1)//2),9*((p-1)//2)
    k,n = dimensions(5)
    assert (k,n)==(16,18) and Q(k*(n+1),3) == Q(304,3)
    gap = Q(n*(n-1),2*3)
    assert gap == 51 and gap / n**3 > Q(1,200)
    assert imbalance(cyclic_positions(k,n)) >= gap
    k,n = dimensions(7)
    assert (k,n)==(24,27) and Q(k*(n+1),3)==224
    print("PASS integral distance failure at 16 x 18 and integral center neighbor at 24 x 27")
    # Strict floor+1 differs from ceiling at exact equality.
    assert Q(b,48) == Q(1,2) and Q(b,49) < Q(1,2)
    small = cyclic_positions(2, 3)
    assert imbalance(small) == Q(4, 3)
    assert imbalance(cyclic_positions(3, 5)) == 12
    assert imbalance(cyclic_positions(24, 35)) == cyclic_gap_sum(24, 35)
    bad = [small[0], (0, 2, 1)]
    assert set(bad[1]) == set(range(3)) and not is_latin(bad)

    print("PASS finite classes 36/39/40, wrong endpoint floor, exact ratios 2/3 and 24/35")
    print("PASS literal cyclic Latin imbalances and rejection of a repeated column")
    print("Scope: finite controls only. Construction, estimate (14), and limit (15) unverified here.")


if __name__ == "__main__":
    main()
