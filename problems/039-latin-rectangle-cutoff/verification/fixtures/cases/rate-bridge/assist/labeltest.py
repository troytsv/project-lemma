"""Exact label, rank and pair-accounting controls for the rate estimate.

Here every calibration choice uses the identity map, with a point-mass law.
The examples sit below the deformation cutoff and make no law-estimate claim.
The fixed tie priority gives row permutations with a known column collision.
"""

from collections import Counter
from fractions import Fraction as Q
from itertools import combinations, product
from math import comb, gcd, isqrt


M, P = 2, 7
T = (1, 2, 3)
STAR = range(1, P)
D = P - 1
PHASES = tuple(product(range(M), repeat=2))
PRIMITIVE = tuple(b for b in PHASES if gcd(*b, M) == 1)
ROWS = tuple(product(PRIMITIVE, T))


def neg(phase):
    return tuple(-a % M for a in phase)


def key(b, label, s):
    _, phase = label
    dot = sum(x * y for x, y in zip(b, phase)) % M
    turn = (Q(s % P, P) + Q(dot, M)) % 1
    return 2 * min(turn, 1 - turn)


def midpoint(pool, threshold):
    smaller = sum(x < threshold for x in pool)
    tied = sum(x == threshold for x in pool)
    return Q(2 * smaller + tied, 2 * len(pool))


def check_copies(copied):
    classes = tuple((0, z) for z in PHASES) + tuple((1, z) for z in copied)
    symbols = tuple(product(classes, T))
    b_count, c_count = len(PRIMITIVE), len(classes)
    k, n = len(ROWS), len(symbols)
    assert b_count == 3 and c_count == M**2 + len(copied)
    assert len(set(symbols)) == n and len(set(ROWS)) == k
    assert 2 * k == b_count * D and 2 * n == c_count * D
    assert k == 9 and n == 3 * (4 + len(copied))
    root = isqrt(c_count - 1) + 1
    scale = c_count * 8 * root**3 + 32 * (15 * c_count)
    assert D < (2 * scale)**2
    assert all((tag, neg(z)) in classes for tag, z in classes)

    full_pool = {b: tuple(key(b, a, s) for a, s in product(classes, STAR))
                 for b in PRIMITIVE}
    mids, positions = {}, {}
    for b, j in ROWS:
        q = (b, j)
        keys = {(a, x): key(b, a, j*x) for a, x in symbols}
        pool = tuple(keys.values())
        assert Counter(full_pool[b]) == Counter({u: 2*v for u, v in Counter(pool).items()})
        positions[q] = {u: i for i, u in enumerate(sorted(symbols, key=keys.__getitem__))}
        assert set(positions[q].values()) == set(range(n))
        for u, v in product(symbols, repeat=2):
            if keys[u] < keys[v]:
                assert positions[q][u] < positions[q][v]
        mids[q] = {u: midpoint(pool, keys[u]) for u in symbols}
        for u in symbols:
            tie_slots = sorted(positions[q][v] for v in symbols if keys[u] == keys[v])
            lo = sum(v < keys[u] for v in pool)
            assert tie_slots == list(range(lo, lo + len(tie_slots)))
            mean_rank = sum(Q(2*i + 1, 2*n) for i in tie_slots) / len(tie_slots)
            assert mids[q][u] == mean_rank == midpoint(full_pool[b], keys[u])

    # Center for unordered position distances, before normalization.
    center = Q(k * (n + 1), 3)
    target = Q(n + 1, 3*n)
    assert target == Q(1, 3) + Q(2, 3*c_count*D)
    assert center == k * n * target
    pairs = tuple(combinations(symbols, 2))
    physical, mid_deviation = {}, {}
    for u, v in product(symbols, repeat=2):
        distance = sum(abs(positions[q][u] - positions[q][v]) for q in ROWS)
        observed = sum(abs(mids[q][u] - mids[q][v]) for q in ROWS) / k
        physical[u, v] = distance
        mid_deviation[u, v] = abs(observed - target) if u != v else Q(0)

    assert sum(physical[pair] for pair in pairs) == comb(n, 2) * center
    raw = sum(abs(physical[pair] - center) for pair in pairs)
    real_normalized = sum(
        abs(Q(physical[u, v], k*n) - target)
        for u, v in product(symbols, repeat=2) if u != v
    ) * Q(k, 2*n**2)
    assert raw / n**3 == real_normalized

    # Unordered midpoint positions are scaled by n; law averages precede abs.
    midpoint_raw = sum(abs(n * sum(abs(mids[q][u] - mids[q][v]) for q in ROWS)
                           - center) for u, v in pairs)
    ordered = sum(mid_deviation.values())
    j_value = Q(k, 2*n**2) * ordered
    assert j_value == midpoint_raw / n**3 > 0
    assert Q(k, n**2) * ordered == 2 * j_value
    assert Q(k, 2*n**2) * (ordered + n*target) > j_value  # Includes true diagonal.

    # Original and copy remain different symbols at equal field position.
    duplicate = [((0, z), x) for z, x in product(copied, T)]
    excluded = sum(mid_deviation[u, ((1, u[0][1]), u[1])] for u in duplicate)
    assert excluded == len(copied) * len(T) * target
    if duplicate:
        u = duplicate[0]
        v = ((1, u[0][1]), u[1])
        assert u != v and mid_deviation[u, v] == target
        assert physical[u, v] > 0
        assert Q(k, 2*n**2) * (ordered - 2*excluded) < j_value

    # Both ordered defect charges must be counted before scaling by k / 2n².
    collision = sum(a != c and a[1] == c[1] for a, c in product(classes, repeat=2))
    mismatch = collision + sum(
        a != (c[0], neg(c[1])) and a[1] == neg(c[1])
        for a, c in product(classes, repeat=2)
    )
    assert collision == 2 * len(copied) and mismatch == 4 * len(copied)
    defect = Q(len(T)**2 * mismatch, 3*D) + Q(len(T) * collision, 3)
    assert Q(k, 2*n**2) * defect == Q(2*b_count*len(copied), 3*c_count**2)

    witness = ((0, (0, 0)), 1)
    repeated = positions[((0, 1), 1)][witness]
    assert repeated == positions[((1, 0), 1)][witness]
    print(f"PASS copies={len(copied)} k={k} n={n} J={j_value} "
          f"raw/n^3={real_normalized} repeated column={repeated}")


if __name__ == "__main__":
    assert sorted(T + tuple(-x % P for x in T)) == list(STAR)
    for copied in ((), ((0, 0),), PHASES):
        check_copies(copied)
