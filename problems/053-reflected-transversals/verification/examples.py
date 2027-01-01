"""Exact reader examples for reflected transversal bounds. Standard Python 3.8+."""
from fractions import Fraction as Q
from itertools import product
from math import ceil, floor
from sys import stdout


def check(ok, message):
    if not ok:
        raise ValueError(message)


def earlier(r):
    """The recurrence in LSCoeffs, starting at index four."""
    b = Q(4, 21)
    for j in range(4, r):
        b = (1 + j * (j - 1) * b) / (j * (j + 1) + 1)
    return r - r * r * b, b


def prices(h, denominator, vertices, edges):
    d = h - 1
    a, b = earlier(d)
    gain = ((2 * d + 1) * b - 1) / (d * d + 1)
    x, y = (a + (d - 1) * gain) / h, (h * b - d * gain) / h
    check((x, y) == (Q(vertices, denominator), Q(edges, denominator)), "prices")
    # Compare at m/n = 1, at contact, and one unit beyond contact.
    a, b = earlier(h)
    check(x + y < a / h + b, "improvement at balance")
    check(x + h * y == a / h + h * b == 1, "contact")
    check(x + (h + 1) * y > a / h + (h + 1) * b, "reversed comparison")
    print(f"Width {h} gives {denominator}*tau <= {vertices}*n + {edges}*m")
    return x, y


def missed(rows, chosen):
    return {i for i, row in enumerate(rows) if row.isdisjoint(chosen)}


def graphs(five, six):
    # Open neighborhoods. A chosen vertex also needs a chosen neighbor.
    V = range(15)
    rows = [{(i + j) % 15 for j in (-3, -2, -1, 1, 2, 3)} for i in V]
    for i, row in enumerate(rows):
        check(row == {j for j in V if 1 <= abs(i - j) <= 3 or abs(i - j) >= 12},
              "cycle distance")
        check(len(row) == 6 and i not in row and all(i in rows[j] for j in row),
              "simple undirected graph of degree six")
    check(rows[0].isdisjoint(rows[7]) and (rows[0] & rows[3]) == {1, 2}
          and (rows[3] & rows[7]) == {4, 5, 6}, "disjoint rows in one component")
    check((rows[0] & rows[6]) == {3}, "moving 7 to 6 restores intersection")
    print("C15^3 has disjoint rows 0 and 7 linked through row 3")

    # If three distinct choices dominate one another, one is adjacent to both
    # others. Their neighborhoods lie within six cycle steps of that vertex.
    failures = sum(bool(missed(rows, triple)) for triple in product(V, repeat=3))
    check(failures == 3375, "a triple dominates")
    check(not missed(rows, (0, 3, 7, 10)), "four-vertex witness")
    check(missed(rows, (0, 3, 7, 11)) == {7, 11}, "moving 10 to 11")
    a, b = earlier(6)
    old = a / 6 + b
    check(six < Q(1, 3) < old, "one-third crossing")
    check((floor(15 * old), floor(15 * six)) == (5, 4), "integer bounds")
    print(f"C15^3 needs four vertices. All {failures} ordered triples fail")
    print(f"At n=15, floor(n*{old}) = 5 and floor(n*{six}) = 4")

    complete = [set(range(6)) - {i} for i in range(6)]
    check(all(len(row) == 5 and missed(complete, [i]) == {i}
              for i, row in enumerate(complete)), "K6 singletons")
    check(not missed(complete, [0, 1]) and 6 * six < 2 <= 6 * five < 3,
          "degree threshold")
    print("K6 needs two vertices. The degree-six formula would allow only one")


def indexed_rows():
    V = set(range(6))
    raw = [V | {j} for j in range(6, 11)]
    rows = [frozenset(edge & V) for edge in raw]
    check(len(rows) == 5 and len(set(rows)) == 1 and len(rows[0]) == 6,
          "five separate edge IDs")
    short = raw[0] - {5}
    check(len(short) == 6 and len(short & V) == 5, "width must be traced on V")

    def degree_five(family):
        return [v for v in V if sum(v in row for row in family) == 5]

    large = degree_five(rows)
    check(len(large) == 6 and not degree_five(set(rows)), "merging equal traces")

    def tally(weights):
        check(min(weights) >= 0 and sum(weights) == Q(len(V), 6), "mass")
        check(all(sum(weights[v] for v in row) == 1 for row in rows), "load")
        heavy = sum(weights[v] == Q(2, 6) for v in large)
        return heavy, len(large) <= len(rows) + 2 * heavy

    split = [Q(1, 3)] * 3 + [0] * 3
    for side in (split, [Q(1, 3) - w for w in split]):
        check(tally(side) == (3, True), "reflection")
    check(tally([Q(1, 6)] * 6) == (0, False), "uniform weights miss the count")
    print("Five equal traces give six degree-five columns, three heavy on each side")


def cover60(x, y):
    n, k, t = 60, 54, 19
    check(n - k == 6 and t + 1 <= n, "cover parameters")
    bound = ceil((t + 1 - n * x) / y)
    margins = [11466 * (n * x + m * y - (t + 1)) for m in (60, 61)]
    check(bound == 61 and margins == [-60, 1469], "cover threshold")
    print(f"C(60,54,19) >= {bound}. Scaled margins at 60 and 61 are -60 and 1469")


if __name__ == "__main__":
    stdout.reconfigure(newline="\n")
    five = prices(5, 51, 11, 8)
    six = prices(6, 11466, 2292, 1529)
    graphs(sum(five), sum(six))
    indexed_rows()
    cover60(*six)
