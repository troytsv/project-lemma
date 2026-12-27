"""Finite controls from displayed rows, independent of the proof and generators."""

from collections import Counter
from fractions import Fraction as Q
from itertools import combinations, permutations, product


def latin(rows):
    symbols = list(range(len(rows[0])))
    assert all(sorted(row) == symbols for row in rows)
    return all(len(set(col)) == len(rows) for col in zip(*rows))


def distances(rows):
    # Each row lists symbols in their physical left-to-right order.
    return {(x, y): sum(abs(row.index(x) - row.index(y)) for row in rows)
            for x, y in combinations(range(len(rows[0])), 2)}


def energy(row, w):
    # w is twice the actual weight. The energy here is four times its value.
    direct = -sum(w[x] * w[y] * abs(i - j)
                  for i, x in enumerate(row) for j, y in enumerate(row))
    prefix = sumsq = 0
    for x in row:
        prefix += w[x]
        sumsq += prefix ** 2
    assert prefix == 0 and direct == 2 * sumsq
    assert 2 * direct >= sum(a * a for a in w)
    return direct


def weights(n):
    if n <= 7:
        alphabet = range(-2, 3) if n <= 4 else (-2, 0, 2)
        yield from (w for w in product(alphabet, repeat=n) if sum(w) == 0)
    else:
        yield (2,) * (n // 2) + (0,) * (n % 2) + (-2,) * (n // 2)
        yield (1, -1) * (n // 2) + (0,) * (n % 2)


def check(rows, valid=True):
    assert latin(rows) is valid
    k, n = len(rows), len(rows[0])
    d = distances(rows)
    center = Q(k * (n + 1), 3)
    assert sum(d.values()) == center * len(d)
    score = sum(abs(delta - center) for delta in d.values())
    for w in weights(n):
        norm = sum(a * a for a in w)
        total = sum(energy(row, w) for row in rows)
        assert total == -2 * sum(w[x] * w[y] * delta for (x, y), delta in d.items())
        assert abs(total - center * norm) <= 2 * score * max(map(abs, w)) ** 2
    # Since pi > 3, substituting 6/9 into (1a) is STRONGER. Samples only.
    sample = Q(n ** 3, 12) * (Q(6, 9) - Q(k, n)) + Q(n * (k - 3), 24)
    assert score >= sample
    return score


def main():
    if not __debug__:
        raise RuntimeError("Run without -O to enable the controls")
    assert check(((0, 1),)) == check(((0, 1), (1, 0))) == 0
    histogram = Counter(check(rows) for rows in product(permutations(range(4)), repeat=2)
                        if latin(rows))
    assert histogram == {Q(8, 3): 48, Q(16, 3): 96, Q(20, 3): 48, Q(8): 24}

    first = (0, 1, 2, 3)
    pair = (first, (1, 0, 3, 2))
    score = check(pair)
    w = (2, 2, -2, -2)
    excess = Q(sum(energy(row, w) for row in pair), 4) - Q(10, 3) * 4
    assert score == Q(16, 3) and excess == 2 * score > score
    assert energy(first, (1, -2, 2, -1)) == 6 < 10  # full norm would fail
    clash = (first, (0, 1, 3, 2))
    assert check(clash, valid=False) == check((first, (2, 3, 1, 0))) == Q(20, 3)

    odd = ((0, 1, 2, 3, 4, 5, 6),
           (1, 2, 3, 4, 5, 6, 0),
           (2, 3, 4, 5, 6, 0, 1))
    assert distances(odd)[0, 1] == 8 and check(odd) == 52
    # Physical samples in the n >= 9 window and at the n >= 24 floor endpoint.
    assert sum(histogram.values()) == 216
    print("histogram", sorted((str(key), val) for key,val in histogram.items()))
    print("factor two", score, excess)
    for k, n in ((5, 9), (14, 24), (15, 24)):
        rows = tuple(tuple((j + r) % n for j in range(n)) for r in range(k))
        score = check(rows)
        assert 4 * k <= 3 * (n - 1)
        print("cyclic", k, n, "I", score)
        if n == 9:
            assert score == Q(580, 3)
        else:
            # Use only the bracket proved directly in AngleControl.lean.
            lo, hi = 6 / Q(63, 20)**2, 6 / Q(25, 8)**2
            assert Q(3,5) < lo < hi < Q(59,96)
            assert 14 < n * lo < n * hi < 15
            assert 14 < n * Q(3,5) < 15
            def lower(t):
                return Q(n**3,12) * (t-Q(k,n)) + Q(n*(k-3),24)
            print("enclosure for (1a)", lower(lo), lower(hi))
            if k == 14:
                assert 0 < lower(lo) < lower(hi) <= score
                assert score >= Q(n*n,96)
            else:
                assert k == 15 and lower(hi) < 0 < score
    print("PASS 216 legal 2x4, signed factor, cuts, column clash, 3x7, 5x9, 14x24, 15x24")


if __name__ == "__main__":
    main()
