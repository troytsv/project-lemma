"""Conventional check of the single remaining upper bound and sharp cap witnesses.
Run python3 -B frontier.py from this directory. See the score-38 section of the paper.
"""
from itertools import combinations, permutations
from time import process_time
from collections import Counter
import classify as c

if not __debug__:
    raise RuntimeError('Run without -O')


def test(A, T):
    if len(set(A)) != 7 or any((2 * x - y in A for x, y in permutations(A, 2))):
        return
    T['APfree'] += 1
    if c.score(A) != 38:
        return
    k = min(c.profile(A))
    T['profile', k] += 1
    assert k <= 30, (A, c.canon(A), c.profile(A))


def lonely():
    """Drop the arrow from vertex 0 on the cycle. The remaining edges form a tree.
    Indices 0 through 5 name the odd labels. The last vector denotes the integer zero."""
    maps = [(1, 2, 3, 4, 5, 0)] + [(1, 2, 3, 0, 0, i) for i in [0, 1, 2, 4]]
    T = Counter()

    def descend(A, F, i):
        if i == 6:
            T['rays'] += 1
            test(tuple((x[0] for x in A)), T)
            return
        delta = c.sub(A[F[i]], A[i])
        for j in range(6):
            if j == F[i]:
                continue
            r = c.sub(delta, c.dbl(A[j]))
            assert any(r)
            B = c.quotient(A, c.primitive(r))
            if c.valid(B):
                descend(B, F, i + 1)
    R = [tuple((int(i == j) for j in range(6))) for i in range(7)]
    for F in maps:
        descend(R, F, 1)
    assert T['rays'] == 2012
    print('single', T, process_time() - t)


def two_start():
    """Put the minority labels first. Use the two half-distance forms and the doubled gap."""
    A, B, C = c.charts()
    yield (A[4], A[5], *A[:4], A[6])
    yield (C[1], C[2], C[0], *C[3:])
    z, d, x, _, y, _, w = A
    yield (z, d, x, c.plus(x, c.dbl(d)), y, c.plus(y, c.dbl(d)), w)


def thin(A):
    """Choose two unresolved survival conditions for the same source. At least one holds.
    The shortest combined list is sufficient."""
    u, v, *B = A
    choices = []
    for a, b in [(u, v), (v, u)]:
        rows = []
        for x in B:
            C = [c.sub(c.dbl(c.sub(a, k)), c.sub(x, l)) for k in [b, *B] for l in B]
            if all((any(r) for r in C)):
                rows.append(set(map(c.primitive, C)))
        choices.extend((R | S for R, S in combinations(rows, 2)))
    assert choices
    goal = min(choices, key=len)
    for row in sorted(goal):
        P = c.quotient(A, row)
        if c.valid(P):
            yield P


def testplane(D, T):
    """At most 38 distinct values may survive projection."""
    U = c.outputs(D)
    T['min2'] = min(len(U), T['min2'])
    assert len(U) > 38
    for v, m in Counter((c.primitive(c.sub(x, y)) for x, y in combinations(U, 2))).items():
        if m >= len(U) - 38:
            T['rays'] += 1
            test(tuple((x[0] for x in c.quotient(D, v))), T)


def follow(name, starts, branch):
    T = Counter(min2=49, min3=49, min4=49)
    frames = set()
    for A in starts:
        T['min4'] = min(T['min4'], len(c.outputs(A)))
        assert len(c.outputs(A)) > 38
        for B in branch(A):
            T['3D'] += 1
            T['min3'] = min(T['min3'], len(c.outputs(B)))
            assert len(c.outputs(B)) > 38
            for C in branch(B):
                T['2D'] += 1
                f = c.frame(C)
                if f not in frames:
                    frames.add(f)
                    testplane(f, T)
    assert (T['min4'], T['min3'], T['min2']) == (46, 43, 39)
    assert (len(frames), T['rays']) == {'pair': (461, 18091), 'excess': (2398, 91249)}[name]
    print(name, len(frames), T, process_time() - t)


WITNESSES = [
    (0, 1, 3, 4, 9, 10, 12),
    (0, 2, 3, 5, 11, 12, 16),
    (0, 1, 3, 4, 10, 11, 13),
    (0, 1, 4, 9, 11, 12, 16),
    (0, 2, 8, 9, 20, 22, 26),
    (0, 2, 3, 5, 13, 14, 18),
    (0, 2, 3, 8, 10, 21, 25),
    (0, 2, 11, 12, 26, 27, 34),
    (0, 2, 7, 19, 24, 26, 27),
    (0, 1, 5, 6, 19, 20, 36),
    (0, 1, 4, 5, 16, 17, 20)
]


def examples():
    expected = {33: 27, 35: 28, 36: 29, 37: 30, 38: 30, 39: 31, 40: 32, 42: 33, 45: 34, 47: 35, 49: 36}
    for A, (s, f) in zip(WITNESSES, expected.items(), strict=True):
        assert len(set(A)) == len(A) == 7
        assert all((x + z != 2 * y for x, y, z in permutations(A, 3)))
        assert c.score(A) == s and min(c.profile(A)) == f
        print('example', s, f, A, c.profile(A))
    for m in range(33, 50):
        low = max((f for s, f in expected.items() if s <= m))
        high = max(27, m - 7) if m <= 36 else 30 if m == 38 else min(36, (105 + 3 * m) // 7)
        assert low == high, (m, low, high)


if __name__ == '__main__':
    t = process_time()
    examples()
    lonely()
    follow('pair', two_start(), thin)
    follow('excess', c.charts(), c.branch)
