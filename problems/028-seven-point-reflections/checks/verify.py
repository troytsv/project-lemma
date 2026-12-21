"""Independent coverage using parallelogram intersections and collision counts.

Run in standard Python 3 without -O, next to shapes.txt. No imports from the
first calculation. Every deletion is recovered by intersecting supports.
"""
from itertools import product, combinations, permutations
from math import gcd
from collections import Counter
from time import process_time
from pathlib import Path

if not __debug__:
    raise RuntimeError('Please run without -O')

t0 = process_time()


def add(u, v):
    return tuple((x + y for x, y in zip(u, v)))


def sub(u, v):
    return tuple((x - y for x, y in zip(u, v)))


def mul(n, u):
    return tuple((n * x for x in u))


def symbols(k):
    return [(0,) * k] + [tuple((int(i == j) for j in range(k))) for i in range(k)]


def good(A):
    E = set(A)
    return len(E) == 7 and all((sub(mul(2, x), y) not in E for x, y in permutations(E, 2)))


def cut(A, eq):
    """This second enumeration eliminates the last available pivot."""
    if not any(eq):
        return A
    i = max((j for j, x in enumerate(eq) if x))
    return tuple((tuple((eq[i] * p[j] - p[i] * v for j, v in enumerate(eq) if j != i)) for p in A))


def hit(A, x):
    choices = {sub(sub(y, z), mul(2, x)) for y, z in permutations(A, 2)}
    for eq in choices:
        yield (eq, cut(A, eq))


def initial():
    """S uses one parallelogram with both sides active, U a length occurring thrice.
    D uses two active sides in distinct parallelograms, T uses one side and its double."""
    Z, a, b, c, d, e = symbols(5)
    A = (Z, a, b, add(a, b), c, d, e)
    yield ('S', A, a, b)
    Z, a, b, c, d = symbols(4)
    A = (Z, a, b, add(a, b), c, add(a, c), d)
    yield ('U', A, a, None)
    for i, (A, P, Q) in enumerate([
        ((Z, a, b, add(a, b), c, d, add(c, d)), (a, b), (c, d)),
        ((Z, a, b, add(a, b), c, add(a, c), d), (a, b), (a, c)),
        ((Z, a, b, add(a, b), c, sub(a, c), d), (a, b), (c, sub(a, c))),
        ((Z, a, b, sub(a, b), c, sub(a, c), d), (b, sub(a, b)), (c, sub(a, c)))
    ]):
        for x, y in product(P, Q):
            if x == y:
                continue
            yield ('D' + str(i), A, x, y)
            for key in (sub(y, mul(2, x)), add(y, mul(2, x)), sub(x, mul(2, y)), add(x, mul(2, y))):
                B = cut(A, key)
                if good(B):
                    yield ('T' + str(i), B, None, None)


def candidates(A, x, y):
    if x is None:
        yield A
        return
    if y is None:
        for eq, B in hit(A, x):
            if good(B):
                yield B
        return
    for eq, B in hit(A, x):
        if not good(B):
            continue
        p, q = cut((x, y), eq)
        if p == q or p == mul(-1, q):
            continue
        for f, C in hit(B, q):
            if good(C):
                yield C


def key3(A):
    """For each maximum-volume tetrahedron use three barycentric coordinates."""

    def det(a, b, c):
        return (a[0] * (b[1] * c[2] - b[2] * c[1])
                + a[1] * (b[2] * c[0] - b[0] * c[2])
                + a[2] * (b[0] * c[1] - b[1] * c[0]))
    h = 0
    for o, x, y, z in combinations(A, 4):
        u, v, w = (sub(x, o), sub(y, o), sub(z, o))
        r = det(u, v, w)
        if not r or abs(r) < h:
            continue
        if abs(r) > h:
            h = abs(r)
            keys = []
        b = []
        for p in A:
            a = sub(p, o)
            d, e, f = (det(a, v, w), det(u, a, w), det(u, v, a))
            b.append(mul(1 if r > 0 else -1, (d, e, f, r - d - e - f)))
        for i, j, k in permutations(range(4), 3):
            keys.append(tuple(sorted(((a[i], a[j], a[k]) for a in b))))
    m = min(keys)
    g = gcd(*(v for p in m for v in p))
    return tuple((tuple((x // g for x in p)) for p in m))


def ray(u, v):
    if u < 0 or (not u and v < 0):
        u, v = (-u, -v)
    d = gcd(u, v)
    return (u // d, v // d)


def project3(B):
    """Try every new reflection coincidence. No weight test at this stage."""
    U = {sub(mul(2, p), q) for p in B for q in B}
    assert len(U) > 36
    rows = set()
    for x, y in combinations(U, 2):
        v = sub(x, y)
        d = gcd(*v)
        if v < tuple((0 for a in v)):
            d = -d
        rows.add(tuple((a // d for a in v)))
    for row in rows:
        A = cut(B, row)
        if good(A):
            yield A


def physical(A):
    """A label loses a value precisely when it belongs to every representing pair."""
    fibers = {}
    for i, x in enumerate(A):
        for j, y in enumerate(A):
            fibers.setdefault(x + x - y, []).append((i, j))
    r = len(fibers)
    copies = 0
    used = set()
    loss = [0] * 7
    for reps in fibers.values():
        fixed = set.intersection(*map(set, reps))
        for i in fixed:
            loss[i] += 1
        for (_, a), (_, b) in combinations(reps, 2):
            copies += 1
            used.add(tuple(sorted([a, b])))
    return (r, copies - len(used), tuple((r - x for x in loss)))


def normalize(A):
    S = sorted(A)
    gaps = [b - a for a, b in zip(S, S[1:])]
    h = gcd(*gaps)
    out = [0]
    for k in min(gaps, gaps[::-1]):
        out.append(out[-1] + k // h)
    return tuple(out)


def final(B, stats):
    """Orient the targets once, try all ordered sources, and require 13 comparisons."""
    s = len({(2 * a - c, 2 * b - d) for a, b in B for c, d in B})
    assert s > 36
    stats['min2'] = min(stats['min2'], s)
    uvs = [(2 * x - 2 * y, 2 * z - 2 * w) for (x, z), (y, w) in permutations(B, 2)]
    freq = Counter()
    g = 0
    for (i, j), (k, l) in combinations(B, 2):
        for u, v in uvs:
            r, t = (u - i + k, v - j + l)
            if r or t:
                freq[ray(r, t)] += 1
            else:
                g += 1
    for (r, t), w in freq.items():
        if g + w < 13:
            continue
        stats['tests'] += 1
        A = {t * i - r * j for i, j in B}
        if len(A) < 7 or {a + b for a, b in combinations(A, 2)} & {2 * a for a in A}:
            continue
        if len({x + x - y for x in A for y in A}) > 36:
            continue
        C = normalize(A)
        if physical(C)[1] >= 2:
            yield C


def generate():
    K3 = set()
    K2 = set()
    stats = Counter(min2=49)
    for name, B, x, y in initial():
        for C in candidates(B, x, y):
            stats[name] += 1
            if len(C[0]) == 3:
                K3.add(key3(C))
            else:
                assert len(C[0]) == 2
                K2.add(C)
    print('rank 3', len(K3), 'direct rank 2', len(K2), 'CPU', process_time() - t0)
    for C in sorted(K3):
        K2.update(project3(C))
    print('all rank 2', len(K2), 'CPU', process_time() - t0)
    return (K2, stats)


def checked(S):
    rows = []
    for A in S:
        assert len(A) == len(set(A)) == 7 and normalize(A) == A
        assert all((x + z != 2 * y for x, y, z in permutations(A, 3)))
        s, e, ds = physical(A)
        assert s <= 36 and e >= 2
        C = tuple((5 - 3 * a for a in reversed(A)))
        assert physical(C) == (s, e, ds[::-1]) and normalize(C) == A
        rows.append((s, *A, *ds))
    return sorted(rows)


def verify(rows, expected):
    assert rows == expected, 'physical list mismatch'


if __name__ == '__main__':
    K2, stats = generate()
    sets = set()
    for B in sorted(K2):
        sets.update(final(B, stats))
    rows = checked(sets)
    source = Path(__file__).with_name('shapes.txt').read_text(encoding='ascii')
    given = [tuple(map(int, line.split())) for line in source.splitlines()]
    verify(rows, given)
    bad = given.copy()
    i = bad.index((36, 0, 1, 3, 4, 10, 11, 13, 29, 30, 30, 32, 29, 29, 29))
    bad[i] = bad[i][:-1] + (28,)
    for mutant in (given[1:], bad):
        try:
            verify(rows, mutant)
        except AssertionError:
            pass
        else:
            raise ArithmeticError('failed negative test')
    low = [a for a in rows if a[0] <= 33]
    assert low == [
        (33, 0, 1, 3, 4, 9, 10, 12, 28, 27, 28, 29, 27, 28, 27),
        (33, 0, 1, 3, 7, 9, 10, 12, 27, 28, 28, 29, 29, 26, 27)
    ]
    assert [r for r in rows if r[0] - min(r[8:]) < 7] == low[:1]
    assert (35, 0, 2, 3, 5, 11, 12, 16, 29, 30, 29, 30, 30, 31, 28) in rows
    assert (36, 0, 1, 3, 4, 10, 11, 13, 29, 30, 30, 32, 29, 29, 29) in rows
    print('independent match', len(rows), 'shapes, 2 mutations rejected', dict(stats), 'CPU', process_time() - t0)
