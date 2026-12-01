"""Check the gap identities from point sets and reproduce the six finite bounds."""
from collections import Counter
from itertools import combinations


def differences(points, n):
    return {(a-b) % n for a in points for b in points}


def small_circles():
    counts = Counter()
    for n in range(4, 16):
        universe = set(range(n))
        for m in range(2, n//3+1):
            for inside in range(1 << (m-2)):
                A = {0, m-1} | {j+1 for j in range(m-2) if inside >> j & 1}
                a = len(A)
                for b in range(max(4, (n+a-1)//a), min(n, (n+2*a)//a)+1):
                    t = a*b-n
                    for tail in combinations(range(1, n), b-1):
                        B = (0, *tail)
                        if {(x+y) % n for x in A for y in B} != universe:
                            continue
                        g = [y-x for x,y in zip(B, (*B[1:], n))]
                        assert all(1 <= gap <= m for gap in g)
                        d = [m-gap for gap in g]
                        adjacent = [x+y for x,y in zip(d, (*d[1:],d[0]))]
                        assert sum(adjacent) == 2*(b*(m-a)+t)
                        counts["mixed covers"] += 1
                        dB = differences(B,n)
                        for k in range(m+1, min(n-m, 4*a-m-t-1)+1):
                            if k in dB:
                                assert 2*m-k in adjacent
                                counts["forced two-gap distances"] += 1
                        if differences(A,n) | dB == universe:
                            counts["physical bases"] += 1
                            u = max(0, 3*m+t-4*a)
                            assert all(j in adjacent for j in range(u+1,m))
                            assert m*m <= u*(u+1)+m+4*(b*(m-a)+t)
    return counts


def finite_bounds():
    bounds = {}
    for a in range(1, 23):
        b = 23-a
        t = a*b-121
        if t < 0:
            continue
        for m in range(a,122):
            u = max(0, 3*m+t-4*a)
            if 121 <= 2*m-1+b*(b-1) and (3*m > 121 or
                    m*m <= u*(u+1)+m+4*(b*(m-a)+t)):
                bounds[a] = m
                break
    assert bounds == {9:11,10:12,11:13,12:15,13:18,14:25}
    return bounds


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    counts = small_circles()
    assert all(counts[s]>0 for s in ("mixed covers", "forced two-gap distances", "physical bases"))
    print(dict(counts))
    print("Minimum lengths permitted by the inequalities:", finite_bounds())
