"""Extrema of independent four-sets among all eight-vertex graphs with ≤6 edges."""
from itertools import combinations
from math import comb


def main():
    vertices = range(8)
    edges = list(combinations(vertices, 2))
    fours = list(map(set, combinations(vertices, 4)))
    full = (1 << len(fours)) - 1
    avoids = [sum(1 << i for i, q in enumerate(fours) if not set(edge) <= q) for edge in edges]
    seen = [0] * 7
    lower = [len(fours)] * 7
    upper = [0] * 7

    def visit(start, size, independent):
        count = independent.bit_count()
        seen[size] += 1
        lower[size] = min(lower[size], count)
        upper[size] = max(upper[size], count)
        if size < 6:
            for i in range(start, len(edges)):
                visit(i+1, size+1, independent & avoids[i])

    visit(0, 0, full)
    assert seen == [comb(28, m) for m in range(7)]
    assert sum(seen) == 499178 and lower == [70, 55, 41, 28, 16, 12, 6]
    assert upper == [70, 55, 45, 39, 36, 35, 35]
    example = {(0, 1), (1, 2), (3, 4), (3, 5), (4, 5), (6, 7)}
    assert sum(all(not set(edge) <= q for edge in example) for q in fours) == 6
    print("edges, graphs, min, max")
    for m in range(7):
        print(m, seen[m], lower[m], upper[m])


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("This checker requires assertions enabled.")
    main()
