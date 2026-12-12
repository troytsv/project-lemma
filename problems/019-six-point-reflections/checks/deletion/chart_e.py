"""Read chart E's literal data and check coverage, lifts, and physical deletions."""
import ast
from itertools import combinations, product
from math import isqrt
import re


def literal(source, name):
    match = re.search(rf"^def {name} : [^\n]+ := ([\[⟨])", source, re.M)
    assert match, name
    start = match.start(1)
    depth = 0
    for i, char in enumerate(source[start:], start):
        depth += (char in "[⟨") - (char in "]⟩")
        if depth == 0:
            return ast.literal_eval(source[start:i + 1].replace("⟨", "(").replace("⟩", ")"))
    raise ValueError(f"Unclosed list in {name}")


def determinant(r, s):
    return r[0] * s[1] - s[0] * r[1]


def proportional(r, s):
    return (any(0 < abs(x) < 29 for x in r[:2])
            and all(r[i] * s[j] == r[j] * s[i] for i, j in combinations(range(3), 2)))


def verify_chart_e(formal, physical):
    text = (formal / "CoverE.lean").read_text(encoding="utf8")
    pool = (formal / "Worst133.lean").read_text(encoding="utf8")
    points = literal(text, "pts")
    assert points == [(0, 0, 0), (0, 0, 1), (0, 0, -4),
                      (1, 0, 0), (1, 0, 2), (0, 1, 0)]
    first, second, invalid, keys = (literal(text, name) for name in ("first", "second", "invalid", "keys"))
    candidates = literal(pool, "candidates")
    moduli = literal(pool, "moduli")
    pairs = tuple(product(range(6), repeat=2))
    reflected = [tuple(2 * a - b for a, b in zip(points[i], points[j])) for i, j in pairs]

    def row(i, j):
        return tuple(a - b for a, b in zip(reflected[i], reflected[j]))

    assert all(0 <= i < j < 36 and len(set(pairs[i] + pairs[j])) < 4 for i, j in invalid)
    persistent = {(3, 10), (20, 24)}
    assert all(row(i, j) == (0, 0, 0) for i, j in persistent)
    forbidden = [row(i, j) for i, j in [*invalid, (3, 17), (3, 32)]]
    for omitted, allowed in [(5, first), (1, second)]:
        for i, j in combinations(range(36), 2):
            support = set(pairs[i] + pairs[j])
            if omitted in support or len(support) < 4:
                continue
            r = row(i, j)
            assert ((i, j) in persistent or (r[:2] == (0, 0) and 0 < abs(r[2]) < 29)
                    or any(proportional(r, s) for s in [*allowed, *forbidden])
                    or all(proportional(r, s) for s in [row(1, 26), row(13, 18)])), (omitted, i, j)

    def fits(r, s, labels):
        a, b, c, u, v, w = labels
        d = b - a
        point = (u - a, w - a, d)
        return (0 < abs(d) < 29 and 0 < abs(determinant(r, s)) < 29
                and c == a - 4 * d and v == u + 2 * d
                and all(sum(k * x for k, x in zip(line, point)) == 0 for line in (r, s)))

    assert len(keys) == len(first) == 6 and len(second) == 23
    for r, keyed in zip(first, keys):
        assert len(keyed) == len(second)
        for s, index in zip(second, keyed):
            assert 0 <= index < len(candidates) and fits(r, s, candidates[index])
    altered = candidates[keys[0][0]].copy()
    altered[2] += 1
    assert not fits(first[0], second[0], altered)

    assert len(candidates) == 133 and {i for group in keys for i in group} == set(range(133))
    assert all(len(xs) == 6 and min(xs) >= 0 and max(xs) <= 47 for xs in candidates)
    primes = [p for p in range(29, 142) if all(p % d for d in range(2, isqrt(p) + 1))]
    assert moduli == [0, *primes]
    # Every reflection of a listed set lies in [-47,94], so primes above 141
    # preserve all equalities already checked in the integer profile.
    for xs, p in product(candidates, moduli):
        outcome = physical(xs, p)
        if outcome is not None:
            original, erased = outcome
            assert original > 27 or min(erased) <= 21, (xs, p, outcome)
    print(f"Chart E checked 138 line crossings and {len(candidates) * len(moduli):,} physical profiles.")
