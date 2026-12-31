"""Exact finite checks for the six-point model. Only the standard library is needed."""
from collections import defaultdict
from itertools import combinations_with_replacement, product

A = (0, 3, 4, 5, 10, 16)
POINTS = ((2, 0), (0, 1), (1, 1), (2, 1), (2, 2), (3, 3))
WRONG = (3, 0, 2, 4, 5, 8)


def check(condition, description):
    if not condition:
        raise ValueError(description)


def classes(points):
    keys = defaultdict(list)
    for i, j in combinations_with_replacement(range(len(points)), 2):
        key = tuple(x + y for x, y in zip(points[i], points[j], strict=True))
        keys[key].append((i, j))
    return {s: tuple(p) for s, p in keys.items()}


def partitions():
    rows = classes([(x,) for x in A])
    plane = classes(POINTS)
    bad = classes([(x, 0) for x in WRONG])
    check(sorted(k for (k,) in rows) ==
          [0, 3, 4, 5, 6, 7, 8, 9, 10, 13, 14, 15, 16, 19, 20, 21, 26, 32], "sums")
    check({x: pairs for (x,), pairs in rows.items() if len(pairs) > 1} ==
          {8: ((1, 3), (2, 2)), 10: ((0, 4), (3, 3)), 20: ((2, 5), (4, 4))}, "repetitions")
    check(sorted(rows.values()) == sorted(plane.values()), "changed sum classes")
    check(tuple(x + 5*y - 2 for x, y in POINTS) == A, "labelling")
    check(all(0 <= u <= 3 for p in POINTS for u in p), "width")
    (x,y), (u,v), (w,z) = POINTS[2:5]
    check((u-x)*(z-y) - (v-y)*(w-x) == 1, "determinant")
    check(len(set(WRONG)) == 6 and min(WRONG) == 0 and max(WRONG) == 8, "injection")
    check(all(any(set(c) <= set(b) for b in bad.values()) for c in rows.values()), "forward")
    check((1, 5) in bad[8, 0] and (3, 3) in bad[8, 0] and
          A[1] + A[5] != A[3] + A[3] and len(bad) < 18, "lost converse")
    print("21 unordered pairs, 18 sums, three repeated classes, determinant 1")
    print("3 + 16 and 5 + 5 both map to 8 in the injective example")


def coordinate():
    counts = []
    for hi in (2, 3):
        images = []
        for f in product(range(hi+1), repeat=6):
            if (f[1]+f[3] == 2*f[2] and f[0]+f[4] == 2*f[3] and
                    f[2]+f[5] == 2*f[4]):
                images.append(f)
        counts.append(len(images))
        if hi == 2:
            check(set(images) == {(v,)*6 for v in range(3)}, "narrow coordinate")
        else:
            check(all(tuple(p[t] for p in POINTS) in images for t in (0, 1)), "width three")
    print("Midpoint-preserving coordinates in [0,2] and [0,3] respectively", *counts)


if __name__ == "__main__":
    partitions()
    coordinate()
