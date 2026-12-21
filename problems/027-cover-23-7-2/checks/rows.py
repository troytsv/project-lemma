"""Generate the low layouts, identifying only verified permutations of rows and columns."""
from itertools import combinations
from time import process_time
from collections import defaultdict


def augmentation(M, n):
    # M sorted. Each column is a set of earlier points.
    rowbits = [1 << i for i in range(n)]
    room = [n + 1 - sum(c.bit_count() - 1 for c in M if c & i) for i in rowbits]
    # The n-1 compulsory overlaps do not spend the two units of excess.
    assert min(room, default=0) >= 0 and max(room, default=0) <= 2
    sat = sum(i for i, b in zip(rowbits, room) if not b)
    one = sum(i for i, b in zip(rowbits, room) if b == 1)
    target = (1 << n) - 1
    use = [j for j, c in enumerate(M) if c.bit_count() < 7]
    for inds in combinations(use, 4):
        if any(i and M[i] == M[i - 1] and i - 1 not in inds for i in inds):
            continue
        a, b, c, d = (M[i] for i in inds)
        if a | b | c | d != target or a.bit_count() + b.bit_count() + c.bit_count() + d.bit_count() > n + 2:
            continue
        both = (a & b) | (c & d) | ((a | b) & (c | d))
        if both & sat or (((a & b) & (c | d)) | ((a | b) & (c & d))) & one:
            continue
        ch = list(M)
        for i in inds:
            ch[i] += 1 << n
        yield tuple(sorted(ch))


def identity(M, n):
    # Row colors for proposing permutations. Only exact mapped equality allows a merge.
    U = [tuple(c for c in M if c >> i & 1) for i in range(n)]
    col = [tuple(j for j in range(n) if c >> j & 1) for c in M]
    r = [tuple(sorted(c.bit_count() for c in row)) for row in U]
    ids = {c: i for i, c in enumerate(sorted(set(r)))}
    sig = {c: tuple(sorted(ids[r[j]] for j in js)) for c, js in zip(M, col)}
    types = tuple(tuple(sorted(sig[c] for c in row)) for row in U)
    return (tuple(sorted(r)), tuple(sorted(types))), types


def bijective(M, R, perm):
    # A candidate merge must pass a fresh literal check on all columns.
    if sorted(perm) != list(range(len(perm))):
        return False
    return tuple(sorted(sum(1 << j for i, j in enumerate(perm) if c >> i & 1) for c in M)) == R


def iso(M, R, A, B, witness=None):
    n = len(A)
    opts = [tuple(j for j in range(n) if A[i] == B[j]) for i in range(n)]
    order = sorted(range(n), key=lambda i:len(opts[i]))
    perm = [-1] * n
    def match(at, seen, mid):
        i = order[at]
        for j in opts[i]:
            b = 1 << j
            if seen & b:
                continue
            # Compare column multisets on the already assigned points.
            new = tuple(t | (b if c >> i & 1 else 0) for t, c in zip(mid, M))
            if tuple(sorted(new)) == tuple(sorted(c & (seen | b) for c in R)):
                perm[i] = j
                if at + 1 == n:
                    if witness is not None:
                        witness[:] = perm
                    return bijective(M, R, perm)
                if match(at + 1, seen | b, new):
                    return True
        return False
    return match(0, 0, (0,) * 15)


def layers():
    states = [(0,) * 15]
    t0 = process_time()
    for n in range(14):
        pool = defaultdict(list)
        count = 0
        for M in states:
            for P in augmentation(M, n):
                count += 1
                key, A = identity(P, n + 1)
                found = pool[key]
                if not any(iso(P, R, A, B) for R, B in found):
                    found.append((P, A))
        states = [M for bucket in pool.values() for M, _ in bucket]
        print(f"lows={n+1:2d} children={count:5d} signatures={len(pool):4d} "
              f"layouts={len(states):4d} cpu={process_time()-t0:.2f}s", flush = True)
        yield n + 1, states
        if not states:
            return
