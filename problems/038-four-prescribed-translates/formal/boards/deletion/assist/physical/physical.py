"""Finite controls for plane deletion and five shifts. Run with Python -I -B."""

from collections import Counter
from itertools import combinations, product
from math import comb


def addition(*moduli):
    def add(x, y):
        return tuple((a + b) % m for a, b, m in zip(x, y, moduli, strict=True))
    return add


def violations(add, rows):
    doubles = [(y, add(y, y)) for y in rows]
    for x, z in product(rows, repeat=2):
        v = add(x, z)
        for y, w in doubles:
            if v == w and not x == y == z:
                yield x, y, z


def free(add, rows):
    return next(violations(add, rows), None) is None


def subsets(rows):
    for k in range(len(rows) + 1):
        yield from map(frozenset, combinations(sorted(rows), k))


def sums(add, rows, shifts):
    return {add(x, t) for x in rows for t in shifts}


def plane(h):
    # G = C_(3h) x C_3. H has axes (h,0), (0,1). For 3 | h no splitting
    # of the projection onto C_h is used, including when a shift wraps.
    return (addition(3*h, 3), {(0, 0), (h, 0), (0, 1), (h, 1)},
            {(h, 0), (2*h, 0), (0, 1), (0, 2)})


def deletion(h, rows, exhaustive=True):
    add, square, cross = plane(h)
    shifts = sums(add, square, {(3*h-1, 2)})
    assert free(add, rows) and free(add, shifts)
    keep = set()
    levels = {x % h for x, _ in rows}
    for u in levels:
        part = {r for r in rows if r[0] % h == u}
        centers = product(range(u, 3*h, h), range(3))
        if any(part == sums(add, cross, {c}) for c in centers):
            keep.update(part)
    n, size = len(rows), len(sums(add, rows, shifts))
    delta = size - 2*n
    assert keep <= rows and n - len(keep) <= 4*delta
    assert len(sums(add, keep, shifts)) == 2*len(keep)
    assert free(addition(h), {(x % h,) for x, _ in keep})
    if n > 4*delta:
        assert keep
    if exhaustive:
        # A greatest subset under inclusion is stronger than maximum size.
        equality = [r for r in subsets(rows) if len(sums(add, r, shifts)) == 2*len(r)]
        assert keep in equality and all(r <= keep for r in equality)
        assert len(equality) == 2**(len(keep)//4)
    return n, size, len(keep)


def planes():
    add, square, _ = plane(1)
    counts = Counter(deletion(1, s) for s in subsets(set(product(range(3), repeat=2)))
                     if free(add, s))
    assert sum(counts.values()) == 172 and counts[4, 8, 4] == 9
    fault = sums(add, square, {(2, 2)})  # S = T, no nonempty remainder at n = 4 delta.
    assert deletion(1, fault) == (4, 9, 0)
    print("plane (n, B, retained) and counts", sorted(counts.items()))

    add, square, cross = plane(27)
    levels = [0, 1, 3, 4, 9, 10, 12]
    for k in (2, 3, 6, 7):
        rows = set()
        for i, u in enumerate(levels[:k]):
            center = (u + 27*(i % 3), (i//2) % 3)
            rows.update(sums(add, square if i == k-1 else cross, {center}))
        n, size, r = deletion(27, rows, exhaustive=k <= 3)
        d = size - 2*n
        assert (n, d, n-r) == (4*k, 1, 4) and n-r > 3*d
        assert (24*d < n) == (k > 6)
        print("one fault", (n, size, r), "24 delta < n", 24*d < n)

    # A free input need not have free occupied cosets before deletion.
    add, _, cross = plane(9)
    rows = sums(add, cross, {(1, 0)}) | {(0, 0), (2, 0)}
    assert not free(addition(9), {(x % 9,) for x, _ in rows})
    assert deletion(9, rows) == (6, 16, 4)
    print("carry quotient rejected before deletion, retained cross free")


def five(add, rows, shifts):
    assert free(add, rows) and free(add, shifts) and len(shifts) >= 5
    n, full = len(rows), sums(add, rows, shifts)
    results = []
    for t in combinations(sorted(shifts), 5):
        mult = Counter(add(x, y) for x in rows for y in t)
        b = len(mult)
        d = b - 2*n
        assert sum(mult.values()) == 5*n and mult.keys() <= full
        triples = [sums(add, rows, a) for a in combinations(t, 3)]
        assert len(triples) == 10 and all(2*n <= len(a) <= b for a in triples)
        misses = 0
        for z, j in mult.items():
            m = sum(z not in a for a in triples)
            assert m == comb(5-j, 3) and m >= max(0, 3-j)
            misses += m
        assert misses == sum(b - len(a) for a in triples)
        assert 3*b - 5*n <= misses <= 10*d
        assert n <= 7*d <= 7*(len(full) - 2*n)
        results.append((b, misses, sorted(set(mult.values()))))
    return len(full), results


def five_controls():
    add = addition(3, 3, 3)
    rows = set(product(range(2), repeat=3))
    t5, t6 = set(sorted(rows)[:5]), set(sorted(rows)[:6])
    assert five(add, set(), t5) == (0, [(0, 0, [])])
    b5, test = five(add, rows, t5)
    b6, restricted = five(add, rows, t6)
    assert (b5, b6) == (22, 24) and test[0][2] == [1, 2, 3, 4, 5]
    assert len(restricted) == 6 and all(b < b6 for b, _, _ in restricted)
    print("five shifts (B, misses, multiplicities)", test, "six shifts", b6,
          "all five-subset sizes", sorted(b for b, _, _ in restricted))

    add, square, cross = plane(2)
    assert free(add, square) and free(add, cross)
    assert len(sums(add, cross, square)) == 2*len(cross)  # Four shifts fail.
    # In C_6 x C_3, the two levels differ by the involution (3,0).
    rows = sums(add, cross, {(0, 0), (3, 0)})
    shifts = square | {(3, 0)}
    for s in (rows, shifts):
        bad = list(violations(add, s))
        assert bad and all(x == z != y for x, y, z in bad)
    assert len(shifts) == 5 and len(sums(add, rows, shifts)) == 2*len(rows) == 16
    print("zero deficit counterexamples (n, shifts, B)", (4, 4, 8),
          "and with repeated endpoints permitted", (8, 5, 16))


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    planes()
    five_controls()
