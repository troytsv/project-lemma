"""Build proof objects, never trusted to establish completeness."""
from collections import Counter, defaultdict
from rows import identity, iso, augmentation


def encode(cols, n):
    return sum(sum((v >> j & 1) << i for i, v in enumerate(cols)) << (16 * j) for j in range(n))


def swaps(src, dst, flag):
    src = list(src)
    for j, v in enumerate(dst):
        k = src.index(v, j)
        if j != k:
            yield flag + (k << 4) + j
            src[k], src[j] = src[j], src[k]
    assert src == list(dst)


def link(M, T, n, target, pi):
    ct = Counter(x - (1 << n) for x in T if x >> n)
    # Recover the initial segment of each run of indistinguishable columns.
    marked = [x for x in M]
    p = 0
    for i, x in enumerate(M):
        if ct[x]:
            ct[x] -= 1
            p += 1 << i
            marked[i] += 1 << n
    assert sorted(marked) == list(T) and p.bit_count() == 4
    old = [sum(1 << k for j, k in enumerate(pi) if c >> j & 1) for c in marked]
    # Code a row swap by bit 8 and two four-bit indices. Clear bit 8 for a column swap.
    codes = list(swaps(pi, range(n + 1), 256)) + list(swaps(old, target, 0))
    assert len(codes) <= 30
    s = sum(step << (9 * i) for i, step in enumerate(codes))
    return p, s, encode(target, n + 1)


def edges(parents, children, n):
    index = defaultdict(list)
    for R in children:
        key, B = identity(R, n + 1)
        index[key].append((R, B))
    for M in parents:
        L = []
        for T in augmentation(M, n):
            key, A = identity(T, n + 1)
            perm = []
            R = next(R for R, B in index[key] if iso(T, R, A, B, perm))
            L.append(link(M, T, n, R, perm))
        yield [n, encode(M, n), L]
