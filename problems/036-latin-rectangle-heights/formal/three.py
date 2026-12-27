"""Three displayed rows. Exhaust the draw words, choosing a concrete bin repair."""
from fractions import Fraction as Q
from functools import lru_cache
from itertools import combinations, permutations, product
from math import isqrt

K = 3
PARENTS = (
    ((0,),) * K,
    ((0, 1), (1, 0), (0, 1)),
    ((0, 1, 2), (1, 2, 0), (1, 0, 2)),
)


def check(test, *details):
    if not test:
        raise AssertionError(details)


def columns(rows):
    return all(len(set(col)) == K for col in zip(*rows))


def draw(parent, word):
    # Reading the old row left to right, spell out each label's occurrences.
    return tuple(tuple(x for label in row for x, a in enumerate(word) if a == label)
                 for row in parent)


@lru_cache(maxsize=4096)
def arrange(a, b, c):
    # Any solution can be column-permuted to have first row a.
    for p in permutations(b):
        if any(x == y for x, y in zip(a, p)):
            continue
        for q in permutations(c):
            if columns((a, p, q)):
                return a, p, q
    return None


def paint(rows, merge=True):
    n = len(rows[0])
    cuts = (*range(0, n - n % K if merge else n, K), n)
    out = [()] * K
    for i, j in zip(cuts, cuts[1:]):
        block = arrange(*(tuple(sorted(row[i:j])) for row in rows))
        if block is None:
            return None
        for r in range(K):
            out[r] += block[r]
    return tuple(out)


def loss(rows, x, y):
    # Symbols x,y in the displayed rows.  k(n+1)/3 = n+1 here.
    return abs(sum(abs(row.index(x) - row.index(y)) for row in rows) - len(rows[0]) - 1)


def exercise(parent, n):
    N = len(parent[0])
    check(all(sorted(r) == list(range(N)) for r in parent) and not columns(parent), parent)
    count = N**n
    s = isqrt(n - 1) + 1
    raw = sum(loss(parent, a, b) for a, b in combinations(range(N), 2))
    old = [[loss(parent, a, b) for b in range(N)] for a in range(N)]
    pairs = tuple(combinations(range(n), 2))
    totals = [0] * len(pairs)
    ideal = collisions = repeats = 0
    for word in product(range(N), repeat=n):
        repeats += len(set(word)) < n
        layout = draw(parent, word)
        result = paint(layout)
        check(result is not None and columns(result), parent, word, result)
        for before, after in zip(layout, result):
            check(sorted(after) == list(range(n)), after)
            for j, x in enumerate(after):
                rank = before.index(x)
                check(min(j//K, n//K - 1) == min(rank//K, n//K - 1)
                      and abs(rank - j) <= 2*K, layout, result, x)
        for i, (x, y) in enumerate(pairs):
            a, b = word[x], word[y]
            ideal += old[a][b] + old[b][a]
            collisions += 2 * (a == b)
            totals[i] += loss(result, x, y)
    ordered = count * n * (n - 1)
    check(repeats and collisions*N == ordered, N, n, collisions)
    check(ideal*N**2 == ordered*(2*raw + N*(N+1)), N, n, ideal)
    check(ideal*N**2 != ordered*2*raw, "missing parent diagonal", N, n)
    pair_cap = Q(2*n*raw, N**3) + K*(s+4*K+3+Q(2*n, N))
    avg = Q(sum(totals), count*n**3)
    cap = Q(raw, N**3) + Q(K, N) + Q(K*(s+4*K+3), 2*n)
    check(Q(max(totals), count) <= pair_cap, N, n, totals)
    check(avg <= pair_cap*len(pairs)/n**3 <= cap, N, n, avg, cap)
    print(f"N={N} n={n} words={count} repeats={repeats} ordered_ideal={Q(ideal,count)} "
          f"mean_normalized={avg} bound={cap}")
    return count


def main():
    tail = draw(PARENTS[0], (0, 0, 0, 0))
    check(paint(tail, False) is None and columns(paint(tail)), "unmerged singleton")
    mixed = draw(PARENTS[1], (0, 0, 1))
    shifts = tuple(r[i:] + r[:i] for i, r in enumerate(mixed))
    check(not columns(shifts) and columns(paint(mixed)), "blind row shifts", shifts)
    total = sum(exercise(p, n) for p in PARENTS for n in (3, 4, 6, 7, 8))
    check(total == 10062, total)
    print(f"PASS k=3, 15 non-Latin parent/width cases, {total} words, "
          "unmerged tail, blind shifts and omitted diagonal rejected")


if __name__ == "__main__":
    main()
