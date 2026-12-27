"""Exact, independent checks on displayed two-row Latin rectangles and all tiny draws."""
from collections import defaultdict
from fractions import Fraction as Q
from itertools import combinations, permutations, product
from math import isqrt

K = 2


def check(ok, *detail):
    if not ok:
        raise AssertionError(detail)


def center(n):
    return Q(K * (n + 1), 3)


def price(rows, x, y):
    distance = sum(abs(row.index(x) - row.index(y)) for row in rows)
    return abs(distance - center(len(rows[0])))


def score(rows):
    return sum(price(rows, x, y) for x, y in combinations(range(len(rows[0])), 2))


def bins(rows, merge=True):
    n = len(rows[0])
    starts = range(0, n - n % K if merge else n, K)
    cuts = (*starts, n)
    return tuple(tuple(sorted(row[a:b])) for row in rows for a, b in zip(cuts, cuts[1:]))


def rectangles(n):
    count = 0
    repairs = {}
    best = None
    for rows in product(permutations(range(n)), repeat=K):
        if any(len(set(col)) != K for col in zip(*rows)):
            continue
        count += 1
        repairs.setdefault(bins(rows), rows)
        best = min(best, (score(rows), rows)) if best else (score(rows), rows)
        if n == 3:
            check(bins(rows, False) != bins(((0, 1, 2),) * K, False), "singleton", rows)
    check(count == {2: 2, 3: 12, 4: 216, 5: 5280}[n], "Latin count", n, count)
    value, witness = best
    print(f"n={n} Latin={count} A={value} f={value/n**3} minimizer={witness}")
    return value, witness, repairs


def sample(data, N, n):
    old, parent, _ = data[N]
    new, _, repairs = data[n]
    s = isqrt(n - 1) + 1
    count = N**n
    pairs = n * (n - 1) // 2
    ideal = repaired = repeats = 0
    moments = defaultdict(lambda: [0, 0, 0, 0])
    for word in product(range(N), repeat=n):
        repeats += len(set(word)) < n
        ideal += sum(price(parent, a, b) for a, b in combinations(word, 2))
        layout = tuple(tuple(sorted(range(n), key=lambda i: (row.index(word[i]), i)))
                       for row in parent)
        fixed = repairs.get(bins(layout))
        check(fixed is not None, "no Latin repair", parent, word, layout)
        repaired += score(fixed)
        for j, row in enumerate(parent):
            for i, a in enumerate(word):
                p = row.index(a)
                rank = layout[j].index(i)
                check(rank == sum(row.index(b) < p or (b == a and t < i)
                                  for t, b in enumerate(word)), "rank", j, i, word)
                check(abs(fixed[j].index(i) - rank) <= 2*K, "movement", layout, fixed)
                m = moments[j, i, a]
                m[0] += 1
                m[1] += rank
                m[2] += rank**2
                m[3] += abs(2*N*rank - n*(2*p+1))
    check(repeats and len(moments) == K*n*N, "coverage", N, n)
    for (j, i, a), (size, total, squares, error) in moments.items():
        p = parent[j].index(a)
        u, v = Q(p + 1, N), Q(p, N)
        mean = Q(total, size)
        var = Q(squares, size) - mean**2
        check(size*N == count and mean == Q((n-1)*p + i, N), "mean", N, n, j, i, a)
        check(var == i*u*(1-u) + (n-1-i)*v*(1-v) <= Q(n-1, 4), "variance", N, n, j, i, a)
        check(Q(error, 2*N*size) <= Q(s, 2) + 1 + Q(n, 2*N), "rank error", N, n, j, i, a)

    # Compare in parent column units before multiplying by n/N.
    ideal /= count
    missing = pairs * 2 * old / N**2
    check(ideal == missing + pairs * center(N) / N and ideal != missing,
          "diagonal", N, n, ideal, missing)
    observed = repaired / count
    cost = (n-1)*K*n*(Q(s,2)+1+Q(n,2*N)+2*K) + pairs*abs(center(n) - Q(n, N)*center(N))
    upper = Q(n, N)*ideal + cost
    limit = old/N**3 + Q(K*(s+4*K+3), 2*n) + Q(K, N)
    check(new <= observed <= upper <= n**3*limit, "bound", N, n, new, observed, upper)
    print(f"N={N} n={n} words={count} repeated={repeats} ideal={ideal} repaired={observed}")
    return count


def main():
    data = {n: rectangles(n) for n in range(2, 6)}
    check(data[2][0] == 0 and data[3][0] == Q(4, 3), "small minima")
    check(bins(((0, 1, 2),)*K) in data[3][2], "merged singleton")
    rows = ((0, 3, 2, 1), (1, 2, 3, 0))
    wrong = sum(abs(sum(abs(r[x] - r[y]) for r in rows) - center(4))
                for x, y in combinations(range(4), 2))
    check(score(rows) == 8 and wrong == Q(16, 3), "entry orientation", score(rows), wrong)
    words = sum(sample(data, N, n) for N in range(2, 5) for n in range(2, 6))
    check(words == 1780, "words", words)
    print("PASS k=2, 12 width pairs, 1780 words; orientation, singleton and diagonal controls")


if __name__ == "__main__":
    main()
