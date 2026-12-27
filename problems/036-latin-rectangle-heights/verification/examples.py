"""Literal checks of the illustrative rows and of the two uses of independence.

From the problem directory, run python3 -I -B verification/examples.py.
Each calculation is finite. The general bounds are proved separately.
"""

from fractions import Fraction as F
from itertools import combinations, permutations, product
from math import gcd
from statistics import mean, pvariance


def check(test, what):
    if not test:
        raise ValueError(what)


def latin(rows):
    n = len(rows[0])
    return (
        all(sorted(row) == list(range(n)) for row in rows)
        and all(len(set(col)) == len(rows) for col in zip(*rows, strict=True))
    )


def scores(rows):
    n, k = len(rows[0]), len(rows)
    total = [
        sum(abs(row.index(x) - row.index(y)) for row in rows)
        for x, y in combinations(range(n), 2)
    ]
    target = F(k * (n + 1), 3)
    if n >= 2:
        check(mean(map(F, total)) == target, "mean pair distance")
    return total, sum(abs(v - target) for v in total)


def two_rows():
    base = (0, 1, 2, 3)
    bad = (base, (0, 2, 3, 1))
    good = (base, (2, 0, 3, 1))
    check(not latin(bad) and latin(good), "column condition")
    check(latin(((0, 1), (1, 0))), "two-column positive control")
    choices = [
        (p, q) for p in permutations((0, 1)) for q in permutations((0, 2))
        if all(x != y for x, y in zip(p, q, strict=True))
    ]
    check(((0, 1), (2, 0)) in choices, "good first bin")
    check(all((p[0], q[0]) != (1, 2) for p, q in choices), "saturated symbol")
    check(scores(good) == ([3, 3, 4, 4, 3, 3], F(8, 3)), "printed distances")
    print("two rows", scores(good), "initial choices", choices)


def yuan():
    # Algorithm 1 and Corollary 2. The entries are positions, so invert
    # each coordinate before using the article's displayed-row scorer.
    moduli = (16, 20, 28, 32, 44, 52, 64, 68, 76, 92, 116, 124, 128, 256)
    for m in moduli:
        units = [a for a in range(1, m // 2 + 1) if gcd(a, m) == 1]
        n = len(units)
        rank = {a: i for i, a in enumerate(units)}
        positions = [
            tuple(rank[min(x*y % m, -x*y % m)] for x in units)
            for y in units[:n // 2]
        ]
        rows = [tuple(p.index(i) for i in range(n)) for p in positions]
        check(latin(rows), "inverse positions")
        distance, imbalance = scores(rows)
        check(6 * min(distance) >= n*n, "minimum distance")
        check(6 * imbalance <= n*n*(n-1), "deficit conversion")
        if m == 16:
            check(positions[1] == (1, 3, 0, 2), "second position list")
            check(rows[1] == (2, 0, 3, 1), "second displayed row")
            check(scores(rows) == scores(positions), "four point coincidence")
    # Inversion changes the general statistic even when both inputs
    # are Latin. The four-point example alone misses this error.
    p = [tuple(range(5)), (1, 0, 3, 4, 2), (2, 3, 4, 0, 1)]
    r = [tuple(a.index(i) for i in range(5)) for a in p]
    check(latin(p) and latin(r), "two legal orientations")
    check(scores(r)[1] == 12 and scores(p)[1] == 18, "orientation control")
    print("Yuan et al.", len(moduli), "moduli, minimum and total checks")


def unit_event():
    def var(m, slopes):
        # S_j is the singleton {j}. For each path count hits in all rows.
        return pvariance([
            F(sum((u + j * v) % m == j for j in range(m)))
            for v in slopes for u in range(m)
        ])
    for m in range(1, 30):
        units = [v for v in range(m) if gcd(v, m) == 1]
        uniform, restricted = var(m, range(m)), var(m, units)
        check(len(units) * restricted <= m * uniform, "unit event")
        if m == 3:
            fixed = var(m, [1])
            check((uniform, restricted, fixed) == (F(2, 3), 1, 2), "fixed slope")
            check(len(units) * fixed > m * uniform, "must condition on the event")
            print("variance for all slopes, units, one unit", uniform, restricted, fixed)


def exchanges():
    # n=19, w=4. Exchange actual lists of positions, not expected centers.
    w = 4
    def centers(u):
        slots = list(range(19))
        size = max(w - u, 0) // 2
        for b in (4, 8):
            for i in range(size):
                a, z = b - 1 - i, b + i
                slots[a], slots[z] = slots[z], slots[a]
        groups = [slots[:4], slots[4:8], slots[8:12], slots[12:]]
        return {x: c for block, c in zip(groups, map(F, ["3/2", "11/2", "19/2", "15"]),
                                         strict=True) for x in block}
    rows = [centers(u) for u in range(8)]
    for p in range(4, 8):
        check(mean(row[p] for row in rows) == p, "interior mean")
    for p, c in ((11, F(19, 2)), (12, 15)):
        check(all(row[p] == c for row in rows), "inactive boundary")
    for p in (4, 7):
        check([u for u in range(8) if rows[u][p] != F(11, 2)] == [0, 1, 2], "crossings")
    # Three occurrences at column 4. Each moves left for u=0,1,2.
    def load(choices):
        return F(sum(rows[u][4] == F(3, 2) for u in choices))
    common = [load((u,) * 3) for u in range(8)]
    independent = [load(t) for t in product(range(8), repeat=3)]
    check(mean(common) == mean(independent) == F(9, 8), "same marginal law")
    check(pvariance(common) == 3 * pvariance(independent), "different tails")
    print("interior and inactive boundaries, equal mean", mean(common),
          "variances", pvariance(common), pvariance(independent))


def three_by_four():
    # A common relabeling preserves all distances, so fix the first row.
    base = tuple(range(4))
    p, q = (base, (0, 3, 1, 2), (2, 0, 3, 1)), (base, (3, 0, 1, 2), (2, 3, 0, 1))
    check(not latin(p) and latin(q), "the repeated 0 and the legal array")
    for a, deviations in ((p, [0, 1, 0, 0, -1, 0]), (q, [-2, 1, 0, 0, 1, 0])):
        dist, _ = scores(a)
        check([x - 5 for x in dist] == deviations, "three-row pair order")
    cases = [(latin(a), scores(a)[1]) for b, c in product(permutations(base), repeat=2)
             for a in [(base, b, c)]]
    valid = [cost for ok, cost in cases if ok]
    check(len(cases) == 576 and len(valid) == 24, "four-column counts")
    check(min(cost for _, cost in cases) == scores(p)[1] == 2, "permutation score")
    check(min(valid) == scores(q)[1] == 4, "Latin score")
    print("3 by 4 labeled counts", 24 * len(cases), 24 * len(valid),
          "minima", scores(p)[1], min(valid))


def repeated_draws():
    # A parent may be narrower than the height or may repeat a column.
    tests = [
        (((0,), (0,)), 2),
        (((0, 1), (1, 0)), 2),
        (((1, 2, 0), (1, 2, 0)), 4),
        (((0, 2, 1), (1, 0, 2), (2, 1, 0)), 5),
    ]
    total = 0
    for parent, n in tests:
        k, width = len(parent), len(parent[0])
        c = F(k * (width + 1), 3)
        distances, score = scores(parent)
        if width == 1:
            check((distances, score) == ([], 0), "empty sum")
        if width == 2:
            check(latin(parent) and score == 0, "zero small-width score")
        # The draws are ordered. The two new symbols are different, even
        # when their old labels coincide.
        losses = []
        ranks = {}
        for g in product(range(width), repeat=n):
            total += 1
            d = sum(abs(row.index(g[0]) - row.index(g[1])) for row in parent)
            losses.append(abs(d - c))
            for j, row in enumerate(parent):
                # Read each row in display order. Within one letter, read
                # occurrences from the first new symbol to the last.
                out = [x for a in row for x, b in enumerate(g) if b == a]
                check(sorted(out) == list(range(n)), "rank permutation")
                for x, old in enumerate(g):
                    p = row.index(old)
                    ranks.setdefault((j, x, p), []).append(out.index(x))
        off = F(2, width**2) * score
        check(mean(losses) == off + c / width, "pair mean with collisions")
        check(mean(losses) != off, "diagonal term is needed")
        for (_, x, p), data in ranks.items():
            check(mean(map(F, data)) == F((n - 1) * p + x, width), "rank mean")
            check(pvariance(map(F, data)) <= F(n, 4), "rank variance")
    print("sampled ranks and diagonal terms", total, "draw lists")


if __name__ == "__main__":
    two_rows()
    yuan()
    unit_event()
    exchanges()
    repeated_draws()
    three_by_four()
