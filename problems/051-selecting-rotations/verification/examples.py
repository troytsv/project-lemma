"""Independent checks for selecting rotations. Coordinates are numbered from zero."""
import math
import sys


def check(ok, label):
    if not ok:
        raise ValueError(label)


def support(indices):
    value = 0
    for i in indices:
        value ^= 1 << i
    return value


def pair(q):
    def y(s):
        return support((s, s + q))
    return (y(0),) if q == 1 else (y(0), y(q) ^ y(1))


def triple(m, jump):
    """Expand the three linear forms on a short word as binary masks."""
    check(m > 0 and m % 6 == 0 and jump % 6 == 2, "parameters")

    def y(i):
        return support((i % m, (i + jump) % m))

    def e(i):
        total = 0
        for j in range(i, m, 6):
            total ^= y(j)
        return total

    return e(2) ^ e(5), e(4), y(0) ^ y(3)


def tests(m, rows, stride=1):
    """Lift the masks to one row. Rotate the input by reading coordinate i+s."""
    n = m * stride
    check(all(0 < mask < 1 << m for mask in rows), "mask bounds")
    bits = [[stride * i for i in range(m) if mask >> i & 1] for mask in rows]
    return [tuple(support((i + s) % n for i in row) for row in bits) for s in range(n)]


def hits(family, word):
    return {s for s, masks in enumerate(family)
            if all((word & mask).bit_count() % 2 == 0 for mask in masks)}


def full(m, rows, stride=1):
    """The binary row spans must all have full dimension and be distinct."""
    family = tests(m, rows, stride)
    seen = set()
    for masks in family:
        span = {0}
        for mask in masks:
            span |= {a ^ mask for a in span}
        check(len(span) == 2 ** len(rows), "rank")
        seen.add(frozenset(span))
    check(len(seen) == len(family), "repeated image")
    return family


def main():
    for m, rows in ((3, pair(1)), (6, pair(2)), (9, pair(3)), (12, triple(12, 8))):
        family = full(m, rows)
        single = set()
        for word in range(1 << m):
            good = hits(family, word)
            check(good, (m, word))
            if len(good) == 1:
                single.update(good)
        check(single == set(range(m)), "missing unique hit")
    check(hits(tests(9, pair(3)), support((6, 7, 8))) == {2}, "length nine")
    print("lengths 3, 6, 9 and 12: all words covered, each index can be the only hit")

    for m, ones in ((12, (3, 7, 11)), (18, (3, 9, 15))):
        check(not hits(tests(m, triple(m, 2)), support(ones)), "wrong jump or parity")
    print("lengths 12 and 18: even jump order and odd row count fail separately")

    rows = triple(12, 8)
    check(rows == tuple(map(support, ((1, 2, 4, 5, 7, 8, 10, 11),
                                      (0, 4, 6, 10), (0, 3, 8, 11)))), "short rows")
    a = full(12, rows, 2)
    check(hits(a, support((6, 7))) == {12, 13}, "two classes")
    check(hits(full(24, triple(24, 8)), support((9, 15, 21))) == {0}, "one class")
    check(36 // math.gcd(36, 8) == 9, "order")
    check(hits(full(36, triple(36, 8)), support(range(9, 36, 6))) == {0}, "length 36")
    print("lengths 24 and 36: interleaved rows and a jump of order nine")

    a = full(12, rows, 4)
    b = full(48, triple(48, 32))
    check(hits(b, support(range(9, 48, 6))) == {0}, "all shifts required")
    packed = {s for s in range(48) if s % 4 != 3}
    changed = (packed - {36}) | {3}
    first = set(range(36))
    witness = hits(a, support((24, 25, 26, 27)))
    check(witness == {36, 37, 38, 39}, "common witness")
    # Each row has a hit by the exhaustive length-12 check above.
    # Count complete rows for a lower bound, then match it on the witness.
    for selected, worst in ((packed, 3), (changed, 2), (first, 0)):
        check(all(sum(s % 3 == r for s in selected) == 12 for r in range(3)), "phase totals")
        check(sum(set(range(r, 48, 4)) <= selected for r in range(4)) == worst, "classes")
        check(len(selected & witness) == worst, "worst hits")
    check((changed & witness) == {37, 38}, "which two losses")
    almost = {s for s in range(48) if not 36 <= s <= 39}
    check(len(almost) == 44 and not (witness & almost), "44 can fail")
    check(hits(b, support((i + 3) % 48 for i in range(9, 48, 6))) == {3}, "two spaces")
    print("length 48: two sets of 36, equal phase totals, worst hits 3 and 0")


if __name__ == "__main__":
    if len(sys.argv) != 1:
        sys.exit("usage: python3 -I -B verification/examples.py")
    main()
