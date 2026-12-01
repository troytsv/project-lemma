"""Check the finite primes left by order-three determinant rectification.

For an n-point subset with n >= 2, translate the first point to zero.
Every order-three relation row is a sum of three directed incidence rows,
restricted to n - 1 columns. An incidence minor is 0 or ±1: expand a row
with at most one nonzero entry, or use zero row sums. By multilinearity
each relation minor of size r has determinant at most 3**r in modulus.

For p > 3**(n - 1), collect all modular order-three relations. Their rank
is unchanged over Q and F_p by the minor bound. Choose pivot rows and columns
with nonzero minor, lift the free entries from F_p to Z, and solve the pivot
equations over Q. The denominators divide the pivot determinant, which
is prime to p, so the rational lift reduces to the original vector. All
relation rows are rational linear combinations of the pivot rows. Thus
equalities persist up to Q, and reduction shows inequalities persist as
well. Clearing denominators preserves all equalities and inequalities.
This is the prime-field specialization of Lev (2008), Theorem 1.

For progression-free integer sets of n = 3, 4, 5 points, translate and
divide by the common power of two in the differences to obtain both parities.
Reflections 2b - c split by the parity of c. A class of c of size m >= 2
contributes at least n + ceil(n/2) + m - 2 by the ordered-translate
argument: two translates overlap in at most floor(n/2) points, and each
later translate adds its largest point. A singleton contributes n.
For n = 3 the split 1+2 gives at least 8. For n = 4 the split 2+2 gives
at least 12, and 1+3 gives at least 4+8 by counting just the internal
reflections of the larger class. For n = 5 the split 2+3 gives at least
17, and 1+4 gives at least 5+12 by the same argument.

Thus for p > 81 the five-point reflection set has at least 17 elements.
The finite checks below give the sharp uniform minimum 16 at p = 17
and the sharp minimum 17 over the range p >= 19, attained at p = 19 and 23.
"""

from collections import Counter
from itertools import combinations
from math import isqrt


def normalized_counts(p):
    """Test every set containing 0 and 1 by explicitly forming reflections."""
    counts = Counter()
    minimum_example = None
    for triple in combinations(range(2, p), 3):
        points = (0, 1, *triple)
        off_diagonal = {(2 * b - c) % p for b in points for c in points if b != c}
        if not off_diagonal.isdisjoint(points):
            continue
        size = len(off_diagonal) + 5
        counts[size] += 1
        if minimum_example is None or size < minimum_example[0]:
            minimum_example = (size, points)
        assert size >= (17 if p >= 19 else 16), (p, points, size)
    return counts, minimum_example


def gap_counts(p):
    """Independently enumerate sets starting at 0 and compute image bitsets.

    Translation alone normalizes a minimum integer representative to zero.
    Here a progression is rejected when each endpoint and their midpoint
    are present, and reflections are counted by testing each output residue.
    """
    counts = Counter()
    inverse_two = (p + 1) // 2
    for a, b, c, d in combinations(range(1, p), 4):
        points = (0, a, b, c, d)
        members = set(points)
        if any((x + y) * inverse_two % p in members for x, y in combinations(points, 2)):
            continue
        # A residue r is present exactly when r + B intersects 2·B.
        point_bits = sum(1 << x for x in points)
        twice_bits = sum(1 << (2 * x % p) for x in points)
        size = sum(
            bool(twice_bits & ((point_bits << residue) | (point_bits >> (p - residue))))
            for residue in range(p)
        )
        counts[size] += 1
        assert size >= (17 if p >= 19 else 16), (p, points, size)
    return counts


def main():
    # The affine map x ↦ (x-u)/(v-u) sends any chosen distinct pair to 0,1,
    # preserving the midpoint condition and applying itself to reflections.
    print("p normalized translation-only minimum witness")
    for p in range(2, 82):
        if any(p % divisor == 0 for divisor in range(2, isqrt(p) + 1)):
            continue
        normalized, minimum = normalized_counts(p)
        translated = gap_counts(p)
        # Count (set, second marked point) with 0 fixed: each translate-only
        # set has four choices, each normalized set has p-1 inverse scalings.
        assert all(
            4 * translated[size] == (p - 1) * normalized[size]
            for size in normalized.keys() | translated.keys()
        ), (p, normalized, translated)
        if p <= 13:
            assert not normalized and not translated, p
        if p in (17, 19, 23):
            assert min(normalized) == (16 if p == 17 else 17), p
        print(p, normalized.total(), translated.total(), minimum, flush=True)


if __name__ == "__main__":
    main()
