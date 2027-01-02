"""Reproduce the finite comparisons. Python 3.11+, standard library only.

blocks() yields one integer mask for each block, with bit i for person i.
This is an independent instance of the binary construction. The Lean proof
handles all targets, without enumerating 13-subsets or using this code.
"""
from collections import Counter
from itertools import combinations
from math import comb


def check(condition, label):
    if not condition:
        raise ValueError(label)


def links(v, k, t):
    if not 0 <= t <= k <= v:
        raise ValueError("invalid parameters")
    result = [1]
    for i in reversed(range(t)):
        result.append(((v - i) * result[-1] + k - i - 1) // (k - i))
    return result


def components():
    """Return (number of cells, weight, omitted sets) for each component."""
    for n in (3, 4, 4):
        yield n, 2, list(combinations(range(n), 2))
    for _ in range(2):
        yield 7, 1, [tuple(j for j in range(7) if (j - i) % 7 not in (0, 1, 3))
                     for i in range(7)]


def omissions():
    """On 36 equal cells, produce 29 ways to leave four cells out."""
    offset = 0
    for n, width, edges in components():
        for edge in edges:
            yield tuple(offset + width * i + j for i in edge for j in range(width))
        offset += n * width
    check(offset == 36, "local size")


def minimum_hit(n, edges):
    for m in range(n + 1):
        for subset in combinations(range(n), m):
            if all(not set(subset).isdisjoint(edge) for edge in edges):
                return m
    raise ValueError("an empty omission")


def parity(x):
    return x.bit_count() % 2


ALL = (1 << 4096) - 1
CELL = (1 << 64) - 1


def label(i):
    # Person i = 512*x + 64*y + z. The thirteenth bit is x dot y.
    return i + (parity((i >> 9) & (i >> 6) & 7) << 12)


def rows():
    columns = [sum(1 << i for i in range(4096) if label(i) & (1 << j)) for j in range(13)]
    for n in range(1, 8192):
        ones = 0
        for j, mask in enumerate(columns):
            if (n >> j) & 1:
                ones ^= mask
        yield n, (ALL ^ ones, ones)


def blocks():
    drops = list(omissions())
    for _, pair in rows():
        for row in pair:
            size = row.bit_count()
            if size == 2048:
                yield row
            elif size == 1792:
                pad = ALL ^ row
                for _ in range(256):
                    bit = pad & -pad
                    row |= bit
                    pad ^= bit
                yield row
            else:
                check(size == 2304, "unrecognized row size")
                cells = [CELL << i for i in range(0, 4096, 64) if row & (1 << i)]
                check(len(cells) == 36 and sum(cells) == row, "nonconstant cell")
                for drop in drops:
                    yield row ^ sum(cells[j] for j in drop)


def audit():
    if not __debug__:
        raise ValueError("run without -O")
    lower = links(4096, 2048, 13)
    check(lower == [1, 3, 7, 15, 31, 63, 127, 255, 511, 1023, 2048, 4099, 8201, 16402],
          "ceiling recursion")
    check((4096 - 4) * 511 == (2048 - 4) * 1023, "exact division at step four")
    print("Schonheim gives 16402, including the exact division at 1023")

    prices = [minimum_hit(n, e) for n, _, e in components()]
    check(prices == [2, 3, 3, 3, 3] and sum(prices) == 14, "blocking all omissions")
    drops = list(omissions())
    check(len(drops) == len(set(drops)) == 29 and all(len(set(d)) == 4 for d in drops),
          "distinct omissions")
    tri = list(combinations(range(3), 2))
    check(minimum_hit(3, tri[:-1]) == 1, "lost omission must reduce local strength")
    print("29 omissions on 36 cells have minimum hitting size 14, dropping a triangle edge gives 13")

    sizes, offsets = Counter(), Counter()
    for n, pair in rows():
        sizes.update(row.bit_count() for row in pair)
        check(pair[0] + pair[1] == ALL and not (pair[0] & pair[1]), "partition")
        if n & 4096 and n % 64 == 0:
            u = parity((n >> 9) & (n >> 6) & 7)
            check(pair[u].bit_count() == 2304, "wrong large offset")
            offsets[u] += 1
        else:
            check(pair[1].bit_count() == 2048, "unbalanced linear form")
    check(sizes == {2048: 16254, 1792: 64, 2304: 64} and offsets == {0: 36, 1: 28},
          "size distribution")
    print("16254 balanced rows and 64 unequal pairs, with 28 large rows at offset one")

    count = 0
    for mask in blocks():
        check(0 < mask <= ALL and mask.bit_count() == 2048, "invalid block")
        count += 1
    check(count == 16254 + 64 + 64 * 29 == 18174, "repaired count")
    check(16 * (1024 - 1) + 4 * 4 * (3 * (128 - 1)) + 6 == 22470, "Morello Theorem 12")
    print("18174 blocks of size 2048, compared with 22470 in Morello's Theorem 12")

    # Six people with six different labels, then six copies of zero.
    sizes = [sum(parity(n & i) for i in range(6)) for n in range(1, 8)]
    check(sorted(abs(3 - a) for a in sizes) == [0] * 4 + [1] * 3, "six distinct labels")
    check(sum((3 - a) ** 2 for a in sizes) == 3, "energy")
    triples = {frozenset(t) for t in combinations(range(6), 3)}
    check(len(triples) == comb(6, 3) == 20, "all triples")
    # For constant labels seven nonzero normals give the same large row.
    check(7 * (len(triples) + 1) == 147 and len(triples) < 7 * len(triples), "shared blocks")
    print("Six identical labels need 20 actual blocks, versus 147 with separate row accounting")

    q = comb(14, 3) + 13
    check(q == 377 and 8 * q == 4 * (q + 377) > 4 * (q + 376), "separate charge")
    check(2 * 24**18 < 25**18 and 2 * 24**17 < 25**17 and 2 * 24**16 >= 25**16, "escape threshold")
    check(64 * 9 * 2**54 <= 2**64 and 12**3 * 3 == 16 * 324, "shared charge")
    check([divmod(324 * (2**(g-1) - g), g) for g in (3, 4)] == [(108, 0), (324, 0)],
          "shared coefficient depends on g")
    print("Separate price 377, at two edits 17 steps suffice and we use 18, shared coefficients 108 and 324 at g=3 and 4")


if __name__ == "__main__":
    audit()
