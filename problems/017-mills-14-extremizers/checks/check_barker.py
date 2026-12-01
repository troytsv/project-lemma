"""Independent finite controls for the 14-vertex Barker extremizer."""

from collections import Counter
from fractions import Fraction
from itertools import combinations, permutations, product
from time import process_time


VERTICES = range(14)
SYMBOLS = range(3)
SPLIT = (1, 0, 0)
# Lexicographic normalized projective points map to the 001 witness labels.
POINT_LABELS = (1, 3, 8, 11, 0, 2, 12, 6, 10, 5, 9, 7, 4)
SECOND_SPLIT_LABEL = 13
# Reference for comparison only, transcribed from 001's verify_witness.py.
REFERENCE = {
    7680: 5, 2209: 3, 4152: 5, 4544: 5, 804: 5, 2132: 5, 1122: 5,
    1164: 5, 9489: 6, 658: 5, 2314: 5, 8777: 6, 12295: 6, 10400: 3,
}


def require(condition, message):
    if not condition:
        raise ValueError(message)


def normalize(point):
    # Each nonzero F_3 scalar is its own inverse.
    first = next(x for x in point if x)
    return tuple((first * x) % 3 for x in point)


def mask(vertices):
    return sum(1 << vertex for vertex in vertices)


def split_plane():
    points = sorted({normalize(v) for v in product(SYMBOLS, repeat=3) if any(v)})
    lines = [
        frozenset(p for p in points if sum(x * y for x, y in zip(p, normal)) % 3 == 0)
        for normal in points
    ]
    require(len(points) == len(set(lines)) == 13, "projective point or line count")
    require(all(len(line) == 4 for line in lines), "projective line rank")
    pairs = Counter(pair for line in lines for pair in combinations(sorted(line), 2))
    require(pairs == Counter(combinations(points, 2)), "projective pair coverage")
    labels = dict(zip(points, POINT_LABELS))
    core = (labels[SPLIT], SECOND_SPLIT_LABEL)
    require(sorted((*labels.values(), core[1])) == list(VERTICES), "relabeling")
    special = next(line for line in lines if SPLIT in line and
                   all((p[1] + p[2]) % 3 == 0 for p in line))
    outside = {labels[p] for p in special if p != SPLIT}
    weights = {}
    for line in lines:
        group = {labels[p] for p in line if p != SPLIT}
        if line == special:
            for x in core:
                weights[mask(group | {x})] = 3
        elif SPLIT in line:
            weights[mask(group | set(core))] = 6
        else:
            weights[mask(group)] = 5
    prices = tuple(3 if x in core else 6 if x in outside else 5 for x in VERTICES)
    return weights, prices


def check_witness(weights):
    require(len(weights) == 14, "edge count")
    require(all(0 < edge < 1 << 14 and weight > 0 for edge, weight in weights.items()),
            "edge or weight range")
    require(all(a & b for a, b in combinations(weights, 2)), "disjoint edges")
    require(Counter((edge.bit_count(), weight) for edge, weight in weights.items())
            == {(4, 5): 9, (4, 3): 2, (5, 6): 3}, "rank and weight profile")
    require(sum(weights.values()) == 69, "weight mass")
    loads = [sum(w for e, w in weights.items() if e & (1 << x)) for x in VERTICES]
    require(loads == [21] * 14, "vertex loads")


def check_dual(weights, prices):
    require(len(prices) == 14 and min(prices) > 0 and sum(prices) == 69, "price vector")
    compatible = 0
    strict_gap = sum(prices)
    for edge in range(1 << 14):
        if any((edge & other) == 0 for other in weights):
            continue
        compatible += 1
        cost = sum(prices[x] for x in VERTICES if edge & (1 << x))
        require(cost >= 21, f"underpriced compatible edge {edge}")
        require((cost == 21) == (edge in weights), f"incorrect dual equality at {edge}")
        if edge not in weights:
            strict_gap = min(strict_gap, cost - 21)
    return compatible, strict_gap


def solve_loads(weights):
    edges = sorted(weights)
    matrix = [
        [Fraction(bool(edge & (1 << x))) for edge in edges] + [Fraction(21)]
        for x in VERTICES
    ]
    for col in VERTICES:
        pivot = next((i for i in range(col, 14) if matrix[i][col]), None)
        require(pivot is not None, "singular incidence matrix")
        matrix[col], matrix[pivot] = matrix[pivot], matrix[col]
        scale = matrix[col][col]
        matrix[col] = [a / scale for a in matrix[col]]
        for i, row in enumerate(matrix):
            if i != col and row[col]:
                matrix[i] = [a - row[col] * b for a, b in zip(row, matrix[col])]
    require(dict(zip(edges, (row[-1] for row in matrix))) == weights, "load solution")


def latin_squares(reduce_column):
    rows = tuple(permutations(SYMBOLS))
    for lower in product(rows, repeat=2):
        square = (tuple(SYMBOLS), *lower)
        if reduce_column and tuple(row[0] for row in square) != tuple(SYMBOLS):
            continue
        if all(len(set(col)) == 3 for col in zip(*square)):
            yield square


def check_reduced_oa():
    # Fix both first rows and the first column of the first square.
    pairs = [
        (a, b)
        for a, b in product(latin_squares(True), latin_squares(False))
        if len({(a[i][j], b[i][j]) for i, j in product(SYMBOLS, repeat=2)}) == 9
    ]
    expected = (
        tuple(tuple((i + j) % 3 for j in SYMBOLS) for i in SYMBOLS),
        tuple(tuple((j - i) % 3 for j in SYMBOLS) for i in SYMBOLS),
    )
    require(pairs == [expected], "reduced orthogonal pair")


def expect_rejection(weights, reason):
    try:
        check_witness(weights)
    except ValueError as error:
        require(str(error) == reason, f"negative control rejected for {error}")
    else:
        raise ValueError(f"negative control did not reject {reason}")


def check_negative_controls(weights):
    corrupted_edge = dict(weights)
    original = next(e for e, w in weights.items() if w == 5)
    disjoint = next(e for e in weights if e != original)
    replacement = next(e for e in range(1, 1 << 14)
                       if e.bit_count() == 4 and e not in weights and not (e & disjoint))
    corrupted_edge[replacement] = corrupted_edge.pop(original)
    expect_rejection(corrupted_edge, "disjoint edges")
    corrupted_weight = dict(weights)
    low = next(e for e, w in weights.items() if w == 3)
    high = next(e for e, w in weights.items() if w == 5)
    corrupted_weight[low], corrupted_weight[high] = corrupted_weight[high], corrupted_weight[low]
    expect_rejection(corrupted_weight, "vertex loads")


def main():
    start = process_time()
    weights, prices = split_plane()
    require(weights == REFERENCE, "001 weighted masks under declared relabeling")
    check_witness(weights)
    compatible, strict_gap = check_dual(weights, prices)
    solve_loads(weights)
    check_negative_controls(weights)
    check_reduced_oa()
    print(f"Barker relabeling, weights, and loads verified on {len(weights)} edges.")
    print(f"Checked all {1 << 14} masks, including {compatible} compatible masks.")
    print(f"Exactly {len(weights)} compatible masks have price 21. The next compatible price is {21 + strict_gap}.")
    print("Unique reduced orthogonal pair and both negative controls verified.")
    print(f"Python CPU seconds: {process_time() - start:.6f}")


if __name__ == "__main__":
    main()
