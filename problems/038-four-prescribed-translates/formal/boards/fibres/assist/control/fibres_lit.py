"""Independent finite inputs for AbelianTriple.Free, sums and AbelianFour.QuotFree.

Run with py -3 -I -B fibres_lit.py. A zero modulus denotes an integer coordinate.
The first two cyclic factors contain the two order-three axes. Reducing their
moduli by three computes the quotient independently of the row construction.
"""
from collections import Counter
from itertools import product


def reduce_point(x, mod):
    assert len(x) == len(mod)
    return tuple(v % m if m else v for v, m in zip(x, mod))


def add(x, y, mod):
    return reduce_point(tuple(u + v for u, v in zip(x, y)), mod)


def violations(points, mod):
    # Enumerate ordered triples, including x = z. Doubling need not be injective.
    doubles = {y: add(y, y, mod) for y in points}
    broken = set()
    for x, z in product(points, repeat=2):
        total = add(x, z, mod)
        broken.update((x, y, z) for y in points if total == doubles[y] and not x == y == z)
    return broken


def check(name, mod, shift, reps, expected, vary=False):
    assert all(m > 0 and m % 3 == 0 for m in mod[:2])
    quot = (mod[0] // 3, mod[1] // 3, *mod[2:])
    tail = (0,) * (len(mod) - 2)
    a, b = (quot[0], 0, *tail), (0, quot[1], *tail)

    def plus(x, y):
        return add(x, y, mod)

    def image(x):
        return reduce_point(x, quot)

    zero = (0,) * len(mod)
    arms = {a, plus(a, a), b, plus(b, b)}
    plane = sorted((i * a[0], j * b[1], *tail) for i, j in product(range(3), repeat=2))
    assert len(arms) == 4 and len(set(plane)) == 9 and {image(h) for h in plane} == {zero}
    square = {zero, a, b, plus(a, b)}
    T = {plus(shift, u) for u in square}
    assert len(T) == 4 and not violations(T, mod)
    occupied = {image(z) for z in reps}
    assert len(occupied) == len(reps)
    bad = violations(occupied, quot)
    assert len(bad) == expected
    seen = set()
    for offsets in product(plane if vary else [zero], repeat=len(reps)):
        centers = [plus(z, h) for z, h in zip(reps, offsets)]
        rows = [{plus(z, v) for v in arms} for z in centers]
        assert all(len(f) == 4 and not violations(f, mod) for f in rows)
        S = frozenset().union(*rows)
        assert len(S) == 4 * len(reps) and {image(x) for x in S} == occupied
        assert S not in seen
        seen.add(S)
        broken = violations(S, mod)
        assert bool(broken) == bool(bad)
        # For every forbidden ordered quotient triple and every middle row,
        # check that some actual pair of endpoints realizes its double.
        assert {(image(x), y, image(z)) for x, y, z in broken} == {
            (i, y, k) for i, j, k in bad for y in S if image(y) == j}
        sums = Counter(plus(x, u) for x in S for u in T)
        assert len(sums) == 2 * len(S) and all(n == 2 for n in sums.values())
        if any(h != zero for h in offsets):
            continue
        print(name, "S,T,sums", (len(S), len(T), len(sums)), "all double",
              "forbidden quotient triples", len(bad), "row witness", min(broken, default=None))
        if name == "even":
            # Ignoring repeated endpoints would accept these rows.
            assert broken and all(x == z != y for x, y, z in broken)
        if name == "carry":
            # Testing the chosen centers in the ambient group misses this obstruction.
            assert not violations(centers, mod) and all(x != z for x, _, z in broken)
        if name == "good":
            # One square replaces a cross. Same free quotient, both inputs free.
            wrong = rows[0] | {plus(centers[1], u) for u in square}
            assert {image(x) for x in wrong} == occupied and not violations(wrong, mod)
            altered = Counter(plus(x, u) for x in wrong for u in T)
            assert len(wrong) == 8 and len(altered) == 17
            assert Counter(altered.values()) == {1: 4, 2: 12, 4: 1}
            print("square replacing one cross", len(altered), "sums, multiplicities",
                  sorted(Counter(altered.values()).items()))
    assert len(seen) == (9 ** len(reps) if vary else 1)
    if vary:
        print(name, "distinct independent center choices checked", len(seen))


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Use Python without -O so all assertions run")
    check("empty", (9, 3), (7, 2), [], 0)
    check("good", (9, 3), (7, 2), [(0, 0), (1, 0)], 0, vary=True)
    check("carry", (9, 3), (7, 2), [(0, 0), (1, 0), (5, 1)], 6)
    check("even", (6, 3), (1, 2), [(0, 0), (3, 0)], 2, vary=True)
    check("mixed", (9, 3, 0, 2), (8, 1, -27, 1),
          [(2, 0, -8, 1), (4, 2, 1, 0), (6, 1, 19, 1)], 0)
