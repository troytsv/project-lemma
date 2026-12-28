"""Exact finite checks for LatinDiscJoin, before calibration or row repair.

m = p = 5 deliberately violates coprimality. Only observation_line and
variation are tested here, never the coprime bias or the final asymptotic.
"""
from collections import Counter
from fractions import Fraction as Q
from itertools import groupby, permutations, product
from math import gcd


H = list(product(range(5), repeat=2))
L = [b for b in H if gcd(*b, 5) == 1]
T, star, regular = (1, 2), range(1, 5), (2, 3)
labels = list(product(H, T))
rows = list(product(L, T))
A, C = (1, 0), (0, 1)
law = (Q(1, 3), Q(2, 3))


def mean(values):
    xs = list(values)
    return sum(xs, Q(0)) / len(xs)


def key(i, a, u):
    # The second map splits some ties. Both maps commute with a -> -a
    # and are strictly increasing on [0,1]. One draw applies to both labels.
    sign = (a in (A, (4, 0))) - (a in (C, (0, 4)))
    return u + i * sign * min(u, 1 - u) / 4


def scores(b):
    def score(a, s):
        t = (Q(s, 5) + Q((a[0]*b[0] + a[1]*b[1]) % 5, 5)) % 1
        return 2 * min(t, 1 - t)
    return {(a, s): score(a, s) for a, s in product(H, star)}


def pool(i, b):
    keys = {(a, s): key(i, a, u) for (a, s), u in raw[b].items()}
    freq = Counter(keys.values())
    # Twice the credit sum, including the queried label itself.
    rank = {v: Q(2*sum(n for w, n in freq.items() if w < v) + freq[v],
                 2*len(keys)) for v in freq}
    pooled = {label: rank[v] for label, v in keys.items()}
    # MidApprox for this finite fixture, F = 0 and K = 1.
    assert all(4*abs(pooled[z] - raw[b][z]) <= 1 for z in keys)
    return pooled, freq


def physical(i, b, j, pooled_freq):
    # Independently build and sort all 50 labels using integer residues.
    keys = {}
    for a, x in labels:
        h = (j*x + b[0]*a[0] + b[1]*a[1]) % 5
        keys[a, x] = key(i, a, Q(2*min(h, 5-h), 5))
    order = sorted(labels, key=keys.get)
    seen = Counter(keys.values())
    assert seen + seen == pooled_freq
    ranks = {}
    for _, group in groupby(enumerate(order), key=lambda entry: keys[entry[1]]):
        block = list(group)
        positions = [Q(2*k + 1, 2*len(order)) for k, _ in block]
        midpoint = mean(positions)
        for _, (a, x) in block:
            ranks[a, x] = midpoint
            assert midpoint == mid[i, b][a, j*x % 5]
        if (i, b, j) == (0, A, 1) and (A, 1) in dict(block).values():
            assert len(block) == 20 and (A, 2) in dict(block).values()
            # Each ordered pair of distinct slots has the same number of
            # completions to a full ordering of the tied block.
            assert mean(abs(x-y) for x, y in permutations(positions, 2)) == Q(7, 50)
    return ranks


def line(d, r):
    return mean(d[s, r*s % 5] for s in star)


def test_pair(a, c):
    # Build the signed change two ways. First subtract raw after mixing
    # distances, then mix the two separate line-minus-product differences.
    delta, short, cost = {}, {}, {}
    for b in L:
        def gap(table, s, t):
            return abs(table[a, s] - table[c, t])

        def pure(i, s, t):
            return gap(mid[i, b], s, t) - gap(raw[b], s, t)

        d = {(s, t): sum(w*gap(mid[i, b], s, t) for i, w in enumerate(law))
             - gap(raw[b], s, t) for s, t in product(star, repeat=2)}
        delta[b] = d
        for r in regular:
            short[b, r] = line(d, r) - mean(d.values())
            for i in range(2):
                cost[b, r, i] = (mean(pure(i, s, r*s % 5) for s in star)
                                 - mean(pure(i, s, t) for s, t in product(star, repeat=2)))
            assert short[b, r] == sum(w*cost[b, r, i] for i, w in enumerate(law))
        assert sum(abs(short[b, r]) for r in regular) <= max(
            sum(abs(cost[b, r, i]) for r in regular) for i in range(2))

    total = 0
    for x, y in permutations(T):
        r = y * pow(x, -1, 5) % 5
        obs = mean(sum(w*abs(actual[i, b, j][a, x] - actual[i, b, j][c, y])
                       for i, w in enumerate(law)) for b, j in rows)
        basic = mean(abs(raw[b][a, s] - raw[b][c, r*s % 5]) for b in L for s in star)
        assert obs - basic == mean(line(delta[b], r) for b in L)
        variation = mean(short[b, r] for b in L)
        assert variation == obs - basic - mean(mean(delta[b].values()) for b in L)
        total += abs(variation)
    assert total <= mean(sum(abs(short[b, r]) for r in regular) for b in L)
    return total


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    assert len(labels) == 50 and len(rows) == 48 and sum(law) == 1
    raw = {b: scores(b) for b in L}
    mid, actual = {}, {}
    for i, b in product(range(2), L):
        mid[i, b], freq = pool(i, b)
        for j in T:
            actual[i, b, j] = physical(i, b, j, freq)

    u, v = (A, 1), (A, 2)
    assert [mid[0, A][A, s] for s in star] == [Q(4, 5), Q(4, 5), Q(2, 5), Q(1, 10)]
    d = {(s, t): abs(mid[0, A][A, s] - mid[0, A][A, t])
         - abs(raw[A][A, s] - raw[A][A, t]) for s, t in product(star, repeat=2)}
    assert mean(d.values()) == -Q(3, 80)
    assert all(line(d, r) - mean(d.values()) == -Q(1, 80) for r in regular)
    assert all(actual[i, A, 1][u] == actual[i, A, 1][v] for i in range(2))
    assert actual[0, A, 2][u] - actual[0, A, 2][v] == Q(7, 10)
    independent = sum(law[i]*law[j]*abs(actual[i, A, 1][u] - actual[j, A, 1][v])
                      for i, j in product(range(2), repeat=2))
    assert independent == Q(2, 25)
    print("b=a=c=(1,0): signed shortfall -1/80, first midpoint gap 0,",
          "expected tie-broken gap 7/50, independent draws", independent)

    # Passing from the two actual multipliers to all four requires averaging
    # over primitive rows. It fails even for the identity key at a fixed b.
    b = (2, 0)
    # For b=(2,0), the four midpoint values are 4/5, 2/5, 1/10, 2/5.
    # The second indices 2,4,1,3 give gaps 2/5, 0, 7/10, 3/10.
    assert [mid[0,b][A,s] for s in star] == [Q(4,5),Q(2,5),Q(1,10),Q(2,5)]
    assert [2*s%5 for s in star] == [2,4,1,3]
    V = [abs(mid[0,b][A,s] - mid[0,b][A,2*s % 5]) for s in star]
    assert V == [Q(2,5),0,Q(7,10),Q(3,10)], V
    assert mean(abs(actual[0, b, j][u] - actual[0, b, j][v]) for j in T) == Q(1, 5)
    assert mean(abs(mid[0, b][A, s] - mid[0, b][A, 2*s % 5]) for s in star) == Q(7, 20)
    print('fixed b=(2,0), ratio 2: two multipliers 1/5 vs all four 7/20')
    totals = [test_pair(A, c) for c in (A, C, (0, 0))]
    print("48 rows x 50 labels x 2 maps, common weights 1/3 and 2/3,",
          "regular absolute variation totals", *totals)
