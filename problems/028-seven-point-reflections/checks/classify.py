"""Seven integers, including all diagonal reflections. No bound on diameter.

Python 3.10+, standard library. Run without -O. Output one canonical set and
its physical deletion scores per line. The paper proves coverage.
"""
from collections import Counter
from itertools import combinations, permutations
from math import gcd
from time import process_time
import sys

if not __debug__:
    raise RuntimeError('Checks require assertions')


def sub(a, b):
    return tuple((x - y for x, y in zip(a, b)))


def dbl(a):
    return tuple((2 * x for x in a))


def plus(a, b):
    return tuple((x + y for x, y in zip(a, b)))


def unsigned(v):
    """Keep the full length. Only orientation is forgotten."""
    return v if next((x for x in v if x), 1) > 0 else tuple((-x for x in v))


def primitive(v):
    g = gcd(*v)
    return unsigned(tuple((x // g for x in v)))


def charts():
    """Repeated source length and a doubled target, by number of shared endpoints."""
    z, a, b, c, d = [(0,) * 4] + [tuple((int(i == j) for j in range(4))) for i in range(4)]
    h = plus(a, dbl(a))
    return [
        (z, a, b, plus(a, b), c, plus(c, dbl(a)), d),
        (z, a, h, b, plus(b, a), c, d),
        (z, a, h, dbl(dbl(a)), b, c, d)
    ]


def valid(B):
    return len(set(B)) == 7 and (not set(map(dbl, B)).intersection((plus(x, y) for x, y in combinations(B, 2))))


def differences(B):
    return Counter((unsigned(sub(x, y)) for x, y in combinations(B, 2)))


def excess(D):
    return sum(((m - 1) * D[dbl(x)] for x, m in D.items()))


def outputs(B):
    return set((sub(dbl(x), y) for x in B for y in B))


def quotient(B, v):
    """The parameter functional annihilates v. Eliminate its first available pivot."""
    i = next((j for j, z in enumerate(v) if z))
    return tuple((tuple((v[i] * x[k] - x[i] * v[k] for k in range(len(v)) if k != i)) for x in B))


def branch(B):
    """A specialization increases E by merging lengths or by creating a new double.
    If E is already large, take all reflection coincidences."""
    D = differences(B)
    U = outputs(B)
    assert len(U) > 36
    if excess(D) >= 2:
        rows = (sub(x, y) for x, y in combinations(U, 2))
    else:
        S = set((plus(a, b) for a, b in combinations(B, 2)))
        rows = [sub(x, y) for x, y in combinations(S, 2)]
        rows.extend((op(dbl(x), y) for x, m in D.items() if m >= 2 for y in D for op in (sub, plus)))
    for v in sorted({primitive(r) for r in rows if any(r)}):
        C = quotient(B, v)
        if valid(C):
            yield C


def frame(B):
    """Use two barycentric coordinates in a triangle of largest absolute determinant.
    Use of a common gcd preserves every rational linear specialization."""
    best = 0
    for o, p, q in combinations(B, 3):
        a, b = sub(p, o)
        c, d = sub(q, o)
        det = a * d - b * c
        if not det or abs(det) < best:
            continue
        if abs(det) > best:
            best = abs(det)
            choices = []
        triples = []
        for z in B:
            x, y = sub(z, o)
            i, j = (x * d - y * c, y * a - x * b)
            triples.append((i, j, det - i - j) if det > 0 else (-i, -j, i + j - det))
        for i, j in permutations(range(3), 2):
            choices.append(tuple(sorted(((u[i], u[j]) for u in triples))))
    assert best
    M = min(choices)
    g = gcd(*(v for p in M for v in p))
    return tuple(((x // g, y // g) for x, y in M))


def canon(A):
    s = sorted(A)
    g = gcd(*(x - s[0] for x in s))
    return min(tuple(((x - s[0]) // g for x in s)), tuple(((s[-1] - x) // g for x in reversed(s))))


def score(A):
    return len({2 * a - b for a in A for b in A})


def profile(A):
    return tuple((score(A[:i] + A[i + 1:]) for i in range(len(A))))


def finish(B, metrics):
    """A qualifying projection must identify at least |U| - 36 pairs of outputs."""
    U = outputs(B)
    assert len(U) > 36
    metrics['smallest 2D score'] = min(metrics['smallest 2D score'], len(U))
    hits = Counter((primitive(sub(x, y)) for x, y in combinations(U, 2)))
    for v, m in hits.items():
        if m < len(U) - 36:
            continue
        metrics['tested directions'] += 1
        C = quotient(B, v)
        if not valid(C) or len(outputs(C)) > 36:
            continue
        A = canon((x[0] for x in C))
        if excess(differences(C)) >= 2:
            yield A


def classify():
    seen = set()
    found = set()
    metrics = Counter({'smallest 2D score': 49})
    for B in charts():
        for C in branch(B):
            metrics['3D'] += 1
            for P in branch(C):
                metrics['2D before reuse'] += 1
                key = frame(P)
                if key not in seen:
                    seen.add(key)
                    found.update(finish(key, metrics))
    metrics['2D'] = len(seen)
    return (found, metrics)


def check_singleton():
    """The other six points must attain the earlier six-point minimum."""
    for C in [(0, 1, 3, 7, 9, 12), (0, 1, 4, 6, 9, 10), (0, 2, 3, 7, 8, 10), (0, 2, 5, 6, 9, 11)]:
        R = {2 * x - y for x in C for y in C}
        allowed = set.intersection(*({v + c for v in R} for c in C))
        possible = {v for v in allowed if v % 2}
        assert len(R) == 26 and possible <= {i + j for i, j in combinations(C, 2)}
        assert possible == {(0, 2, 3, 7, 8, 10): {9, 11}, (0, 2, 5, 6, 9, 11): {9, 11, 13}}.get(C, set())


if __name__ == '__main__':
    t = process_time()
    check_singleton()
    shapes, metrics = classify()
    print(dict(metrics), file=sys.stderr)
    H = Counter()
    for A in sorted(shapes, key=lambda A: (score(A), A)):
        s = score(A)
        ds = profile(A)
        H[s, min(ds)] += 1
        assert 33 <= s <= 36 and all((2 * x - y not in A for x, y in permutations(A, 2)))
        assert (s - min(ds) < 7) == (A == (0, 1, 3, 4, 9, 10, 12))
        print(s, *A, *ds)
    print('histogram', dict(H), 'CPU', process_time() - t, file=sys.stderr)
