"""Literal finite controls only. Width 2 does not test the large-width hypotheses."""
from itertools import combinations, permutations, product

if not __debug__:
    raise RuntimeError("run without -O")

# Entries are symbols in physical column order, indexed from zero.
raw = ((1, 0, 2, 3, 4, 5, 6, 7, 8),
       (2, 0, 3, 4, 5, 6, 7, 8, 1),
       (3, 4, 0, 5, 6, 7, 8, 1, 2))
k, n, w = 3, 9, 2
I, X = range(k), range(n)
bins = ((0, 1), (2, 3), (4, 5), (6, 7, 8))  # remainder merged
pairs = tuple(combinations(X, 2))


def positions(board):
    assert len(board) == k and all(sorted(row) == list(X) for row in board)
    return tuple(tuple(row.index(x) for x in X) for row in board)


def latin(board):
    return all(len(set(col)) == k for col in zip(*board))


def score(board):
    # Read distances from column pairs, independently of the inverse rows.
    totals = dict.fromkeys(pairs, 0)
    for row in board:
        for a, b in pairs:
            totals[tuple(sorted((row[a], row[b])))] += b - a
    pos = positions(board)
    for (x, y), d in totals.items():
        assert d == sum(abs(p[x] - p[y]) for p in pos)
    assert k * (n + 1) == 3 * 10
    return sum(abs(d - 10) for d in totals.values())


def assign(coins):
    # Assign.reach at w=2. One coin per row drives both ordinary boundaries.
    rows = []
    for row, u in zip(raw, coins):
        a = list(row)
        if u == 0:
            a[1], a[2], a[3], a[4] = a[2], a[1], a[4], a[3]
        rows.append(tuple(frozenset(a[j] for j in cols) for cols in bins))
    return tuple(rows)


def loads(rows):
    return {(d, x): sum(x in row[d] for row in rows)
            for d in range(len(bins)) for x in X}


def excess(rows):
    return {(d, x) for (d, x), t in loads(rows).items() if t > len(bins[d])}


P = positions(raw)
assert not latin(raw) and [row[1] for row in raw] == [0, 0, 4]
assert sum(abs(p[0] - p[1]) for p in P) == 13
assert sum(abs(row[0] - row[1]) for row in raw) == 4  # wrong direction

# Every window fits rho=1/2, C=2. With the SAME C, k/(n-1) fails at [1,3).
for x in X:
    for a in range(n + 1):
        for b in range(a, n + 1):
            t = sum(a <= p[x] < b for p in P)
            assert 2 * (t - 2) <= b - a
            if (x, a, b) == (0, 1, 3):
                assert t == 3 and (n - 1) * (t - 2) > k * (b - a)

coins = range(2 * w)
shared = [assign((u,) * k) for u in coins]
mixed = [assign(c) for c in product(coins, repeat=k)]
assert all(not excess(rows) for rows in shared)
assert sum(bool(excess(rows)) for rows in mixed) == 15
# Equal means do not give equal overload probabilities.
A, B = list(map(loads, shared)), list(map(loads, mixed))
for key in A[0]:
    assert sum(r[key] for r in B) == 16 * sum(r[key] for r in A)
assert sum(r[0, 0] for r in A) == 7

good = assign((0, 1, 1))
assert not excess(good) and loads(good)[3, 8] == 3
# The same coin drives both boundaries. Changing the last row alone crowds
# symbol 4 in bin 1 and symbol 5 in bin 2. Leaving row zero unswapped
# removes the first overload and creates one in bin 0 instead.
assert excess(assign((0, 1, 0))) == {(1, 4), (2, 5)}
assert excess(assign((1, 1, 0))) == {(0, 0), (2, 5)}
assert excess(assign((0, 0, 1))) == {(1, 0)}

# Explicit edge coloring. Each color is one physical column of its bin.
paint = ((1, 2, 0, 4, 3, 5, 6, 7, 8),
         (2, 0, 4, 3, 5, 6, 7, 8, 1),
         (3, 4, 5, 0, 6, 7, 8, 1, 2))
assert latin(paint)
assert all({paint[i][c] for c in cols} == good[i][d]
           for i in I for d, cols in enumerate(bins))

# Center, shifts and bills in half-column units. The bill includes its diagonal.
mid = [{x: cols[0] + cols[-1] for d, cols in enumerate(bins) for x in row[d]}
       for row in good]


def bill(delta):
    return sum(abs(sum((-1 if P[i][x] < P[i][y] else 1) * delta(i, x) for i in I))
               for x in X for y in X)


before = score(raw)
shift = bill(lambda i, x: mid[i][x] - 2 * P[i][x])
scores, offsets = [], []
for palette in product(*(permutations(cols) for cols in bins)):
    board = tuple(tuple(row[c] for block in palette for c in block) for row in paint)
    assert latin(board)
    Q = positions(board)
    assert all(abs(Q[i][x] - P[i][x]) <= 2 * w for i in I for x in X)
    offset = bill(lambda i, x: 2 * Q[i][x] - mid[i][x])
    linear = reversals = 0
    for x, y in pairs:
        signed = 0
        for p, q in zip(P, Q):
            old, new = p[x] - p[y], q[x] - q[y]
            step = (1 if old > 0 else -1) * (new - old)
            loss = 2 * abs(new) if old * new < 0 else 0
            assert abs(new) - abs(old) == step + loss
            signed += step
            reversals += loss
        linear += abs(signed)
    after = score(board)
    assert 2 * linear <= shift + offset and reversals <= 136 * k * n * w**2
    assert abs(after - before) <= linear + reversals
    scores.append(after)
    offsets.append(offset)

# Reversing the first two columns alone lowers the score by six.
assert len(scores) == 48 and (before, scores[0], scores[24]) == (124, 128, 122)
# The incorrect forward orientation even loses the change of score.
assert score(P) == 110
assert score(positions(paint)) == 104
assert score(positions(tuple((row[1], row[0], *row[2:]) for row in paint))) == 104
print("forward instead of inverse", score(P), score(positions(paint)), 104)
assert k <= 2**2 and sum(offsets) <= 48 * 2 * (2 * n**2 * 2 * w)
print("3x9 PASS, shared overload 0/4, mixed 15/64, raw", before,
      "painted", score(paint), "48 palette range", min(scores), max(scores),
      "twice shift bill", shift, "sum of twice offset bills", sum(offsets))
