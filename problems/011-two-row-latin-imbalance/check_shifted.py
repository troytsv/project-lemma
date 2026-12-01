"""Replay the shifted-cap budget on literal two-row Latin rectangles using integers."""
from itertools import combinations, permutations
from random import Random


def check(rows, all_caps):
    n = len(rows[0])
    ranks = []
    for row in rows:
        assert sorted(row) == list(range(n))
        ranks.append([row.index(i) for i in range(n)])
    assert all(a != b for a, b in zip(*rows))
    pairs = [(abs(ranks[0][i] - ranks[0][j]), abs(ranks[1][i] - ranks[1][j]))
             for i, j in combinations(range(n), 2)]
    triple = sum(abs(3 * (a + b) - 2 * (n + 1)) for a, b in pairs)
    caps = range((n + 1) // 2, n + 1) if all_caps else [n - 13 * n // 30]
    for h in caps:
        m = n - h
        k = max(0, (2 * (n + 1) + 2) // 3 - h)
        penalty = 2 * sum(max(0, k - a) for a, b in pairs if b > h)
        assert penalty <= m * k * k
        assert n**3 - n - 4*n*(n+1) + 2*(m**3-m) - 12*m*k*k <= 4*triple


if __name__ == "__main__":
    small = 0
    for n in range(2, 9):
        row = list(range(n))
        for second in permutations(row):
            if all(a != b for a, b in zip(row, second)):
                check([row, second], True)
                small += 1
    rng = Random(11002)
    for n in range(31, 91):
        row = list(range(n))
        rng.shuffle(row)
        offset = rng.randrange(1, n)
        check([row, row[offset:] + row[:offset]], False)
    # At a=0, b=t, z=1 the raw signed estimate exceeds the deviation by 2(t-h).
    a, b, h, t, z = 0, 20, 17, 20, 1
    raw = -z*(a + min(b, h) - t) + max(0, b-h)
    assert raw - abs(a+b-t) == 6
    print(f"PASS {small} derangements at all admissible caps through n=8, 60 larger rectangles")
    print("PASS omitting the short-distance penalty gives a false pointwise inequality")
