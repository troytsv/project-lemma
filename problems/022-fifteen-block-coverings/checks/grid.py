"""Reconstruct Theorem 2 from relabelled weighted sets, including absent types."""

from collections import Counter
from fractions import Fraction
from itertools import product

LABELS = frozenset(range(15))
AXIS = range(3)


def bits(edge):
    return sum(1 << v for v in edge)


def point(x, y, sign=-1):
    return frozenset((x, 3 + y, 6 + (x + y) % 3, 9 + (x + sign * y) % 3))


def cell(row, omitted):
    return frozenset(range(3 * row, 3 * row + 3)) | (frozenset((12, 13, 14)) - {12 + omitted})


def create(matrix, permutation):
    """Add one nonempty type of weight zero to test deletion."""
    assert frozenset(permutation) == LABELS

    def scatter(edge):
        return frozenset(permutation[i] for i in edge)

    family = {scatter(point(x, y)): 5 for x, y in product(AXIS, repeat=2)}
    for i, row in enumerate(matrix):
        for j, weight in enumerate(row):
            if weight:
                family[scatter(cell(i, j))] = weight
    family[LABELS] = 0
    return family


def only(values):
    value, = values
    return value


def recover(fours, rows, extras):
    """Two axes orient all four classes without the generating permutation."""
    for i in range(4):
        for j in range(i):
            observed = Counter((only(p & rows[i]), only(p & rows[j])) for p in fours)
            assert observed == Counter(product(rows[i], rows[j]))

    def meet(a, b):
        return only(p for p in fours if a in p and b in p)

    first = sorted(rows[0])
    anchor = min(rows[1])
    third, fourth = ([only(meet(i, anchor) & row) for i in first] for row in rows[2:])
    second = [only(meet(first[0], j) & rows[1]) for j in third]
    sigma = first + second + third + fourth + extras
    assert frozenset(sigma) == LABELS
    for x, y in product(AXIS, repeat=2):
        assert frozenset(sigma[i] for i in point(x, y)) == meet(first[x], second[y])
    return sigma


def check_transport(family, expected, sigma):
    """Compare all subset weights. Raw values off the family are arbitrary."""
    given = {bits(p): w for p, w in family.items()}
    target = {bits(p): w for p, w in expected.items()}

    def raw(mask):
        return given.get(mask, 997)

    masks = [0] * (1 << 15)
    off_domain = unmoved = 0
    for p in range(len(masks)):
        if p:
            bit = p & -p
            masks[p] = masks[p ^ bit] | (1 << sigma[bit.bit_length() - 1])
        q = masks[p]
        value = target.get(p, 0)
        assert (raw(q) if q in given else 0) == value
        off_domain += raw(q) != value
        unmoved += (raw(p) if q in given else 0) != value
    assert len(set(masks)) == 1 << 15
    assert off_domain == len(masks) - len(given) and unmoved > 0


def reconstruct(family):
    assert all(w >= 0 for w in family.values()) and sum(family.values()) == 81
    assert all(p & q for p, q in product(family, repeat=2))
    assert all(sum(w for p, w in family.items() if i in p) == 24 for i in LABELS)
    positive = {p: w for p, w in family.items() if w > 0}
    fours = {p for p in positive if len(p) == 4}
    old = frozenset.union(*fours)
    extras = sorted(LABELS - old)
    rows = sorted({p & old for p in positive if p not in fours}, key=bits)
    assert len(fours) == 9 and len(old) == 12 and len(extras) == 3 and len(rows) == 4
    assert all(len(r) == 3 for r in rows) and frozenset.union(*rows) == old
    sigma = recover(fours, rows, extras)

    def image(edge):
        return frozenset(sigma[i] for i in edge)

    matrix = [[positive.get(row | (frozenset(extras) - {t}), 0) for t in extras] for row in rows]
    assert list(map(sum, matrix)) == [9] * 4 and list(map(sum, zip(*matrix))) == [12] * 3
    expected = {point(x, y): 5 for x, y in product(AXIS, repeat=2)}
    for i, row in enumerate(matrix):
        for j, weight in enumerate(row):
            assert image(cell(i, j)) == rows[i] | (frozenset(extras) - {extras[j]})
            if weight:
                expected[cell(i, j)] = weight
    assert {image(p): w for p, w in expected.items()} == positive
    check_transport(family, expected, sigma)
    return len(positive)


def checks():
    if not __debug__:
        raise RuntimeError("The examples require Python assertions.")
    dense = [[2, 5, 2], [1, 5, 3], [5, 1, 3], [4, 1, 4]]
    sparse = [[9, 0, 0], [3, 6, 0], [0, 6, 3], [0, 0, 9]]
    mixed = [[Fraction(4*p + 3*q, 7) for p, q in zip(a, b)] for a, b in zip(dense, sparse)]
    # Repeating the plus diagonal gives a disjoint pair that no relabelling can repair.
    assert point(0, 0, 1).isdisjoint(point(1, 1, 1))
    assert point(0, 0) & point(1, 1) == {9}
    for matrix, k, t, size in [(dense, 7, 5, 21), (sparse, 2, 10, 15), (mixed, 11, 8, 21)]:
        assert reconstruct(create(matrix, [(k*x + t) % 15 for x in LABELS])) == size


if __name__ == "__main__":
    checks()
