"""Exhaust small displayed rows, scoring each unordered symbol pair exactly."""
from fractions import Fraction
from itertools import combinations, permutations, product
from math import factorial


def check(ok, *details):
    if not ok:
        raise AssertionError(details)


def latin(rows):
    return all(len(set(col)) == len(rows) for col in zip(*rows))


def score3(rows, wrong=False):
    k, n = len(rows), len(rows[0])
    total = 0
    for a, b in combinations(range(n), 2):
        distance = sum(abs(r[a] - r[b]) if wrong else abs(r.index(a) - r.index(b))
                       for r in rows)
        total += abs(3*distance - k*(n+1))
    return total


def compare(k, n, expected_raw, expected_latin):
    # Relabel symbols in first-row order. This preserves the score and column
    # injectivity, and every representative has exactly n! labeled copies.
    first = tuple(range(n))
    raw = []
    legal = []
    for rest in product(permutations(first), repeat=k-1):
        rows = (first,) + rest
        cost = score3(rows)
        raw.append(cost)
        if latin(rows):
            legal.append(cost)
    check((len(raw), len(legal)) == (expected_raw, expected_latin), k, n, len(raw), len(legal))
    a, b = min(raw), min(legal)
    check(a <= b and len(raw) > len(legal), k, n, a, b)
    print(f"{k}x{n} raw/Latin counts fixed={len(raw)}/{len(legal)} "
          f"labeled={factorial(n)*len(raw)}/{factorial(n)*len(legal)} "
          f"min raw {Fraction(a,3)} {'<' if a < b else '='} min Latin {Fraction(b,3)}")


def main():
    # Equal optimal values can coexist with a forbidden raw minimizer.
    repeated = ((0, 1), (0, 1))
    square = ((0, 1), (1, 0))
    check(not latin(repeated) and latin(square) and score3(repeated) == score3(square) == 0,
          "column restriction")
    rows = ((0, 3, 2, 1), (1, 2, 3, 0), (2, 0, 1, 3))
    check(latin(rows) and score3(rows) == 12 and score3(rows, wrong=True) == 24,
          "entries mistaken for positions", rows)
    for case in ((2, 2, 2, 1), (2, 3, 6, 2), (2, 4, 24, 9),
                 (3, 3, 36, 2), (3, 4, 576, 24), (4, 4, 13824, 24)):
        compare(*case)
    print("PASS six sizes, strict inclusion at equal 2x2 minima, 3x4 score 4 vs wrong 8")


if __name__ == "__main__":
    main()
