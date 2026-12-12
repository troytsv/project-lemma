"""Reconstruct the paper's examples and check the resulting blocks and spokes.

Python 3.10+, standard library only. These finite tests check constructions.
The universal upper bounds and optimality statements require the proofs.
"""

import ast
from itertools import combinations, product
from math import comb
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]


def bounds(k):
    a = 5 * k // 24
    loss = 2 if k % 16 in (1, 7, 8) else 0 if k % 16 in (0, 4, 6, 9, 10) else 1
    return (23 * k // 7 - int(k % 21 in (1, 2, 6, 7, 11, 14, 15, 18, 19)),
            max(3 * k + 9 * a // 5, 4 * k - 3 * (a + 1)), 55 * k // 16 - loss)


def check_pairs(blocks, v):
    # Each bit in together[x] records an actual point sharing a block with x.
    together = [0] * v
    for block in blocks:
        mask = sum(1 << y for y in block)
        for x in block:
            together[x] |= mask
    assert all(mask == (1 << v) - 1 for mask in together), "uncovered pair"
    return comb(v, 2)


def check_cover(points, m, k, v):
    assert len(points) == v and all(p and p <= set(range(m)) for p in points)
    blocks = [{x for x, p in enumerate(points) if j in p} for j in range(m)]
    assert all(len(block) <= k for block in blocks), "excess load"
    check_pairs(blocks, v)
    if v >= k:
        for block in blocks:
            block.update(sorted(set(range(v)) - block)[:k - len(block)])
            assert len(block) == k
        check_pairs(blocks, v)
    return blocks


def grid_points(x, table):
    points = []
    for i, j in product(range(3), repeat=2):
        points.extend([{i, 3 + j, 6 + (i + j) % 3, 9 + (i - j) % 3}] * x)
    for i, row in enumerate(table):
        for omitted, copies in enumerate(row, 12):
            assert copies >= 0
            points.extend([set(range(3 * i, 3 * i + 3)) | ({12, 13, 14} - {omitted})] * copies)
    return points


def fifteen(k, lines=(3, 4, 5)):
    steps, residue = divmod(k - 27, 24)
    initial = 27 + residue
    x, r = divmod(4 * initial - bounds(initial)[1], 3)
    d = initial - 3 * x
    m = max(0, 3 * d + 2 * r - initial)
    b = d - r - m
    u, w = b // 2, b - b // 2
    assert steps >= 0 and x >= 0 and d >= 3 * r and b >= 0
    if k == 49:
        assert (x, r, d, m, u, w) == (10, 1, 19, 10, 4, 4)
    x += 5 * steps
    d += 9 * steps
    m, u, w = (entry + 3 * steps for entry in (m, u, w))
    points = grid_points(x, [[d - 3*r, 0, 0], [m, u, w], [0, d, 0], [0, 0, d]])
    for line in lines:
        points.extend([{0, 1, 2, line, 12}] * r)
    return points


def read_table():
    # Reweighted de Heer–Muir (2010) types in the manuscript's printed order.
    codes = "0567 1589 378a 369c 279d 16abd 08bcd 0123e 479be 25ace 2468f 09af 17cf 345df"
    types = [[int(c, 16) for c in word] for word in codes.split()]
    lean = (ROOT / "formal/Applications47.lean").read_text(encoding="utf-8")

    def vector(name):
        body = lean.split("private def " + name + " ", 1)[1].split(":=", 1)[1]
        return ast.literal_eval(body.split("private def", 1)[0].replace("!", "").strip())

    assert vector("sites") == types
    step, rows = vector("step"), vector("row")
    assert len(rows) == 16
    tex = (ROOT / "paper/sixteen-rows.tex").read_text(encoding="utf-8").splitlines()
    for line, name, row in zip(tex, [r"\text{Step}", *map(str, range(16))], [step, *rows], strict=True):
        cells = line.split(r"\\", 1)[0].split("&")
        assert cells[0] == name and list(map(int, cells[1:])) == [*row, sum(row)]
    return [set(p) for p in types], step, rows


def sixteen(types, step, rows, k):
    q, r = divmod(k, 16)
    points = []
    for p, s, n in zip(types, step, rows[r], strict=True):
        assert s >= 0 and n >= 0
        points.extend([p] * (q * s + n))
    return points


def check_stars():
    stars = [{frozenset((-1, x)) for x in pair} for pair in [(0, 1), (1, 2), (2, 0)]]
    spokes = sorted(set.union(*stars), key=sorted)
    assert len(spokes) == 3
    for family, minimum in [(stars, 3), (stars[:2], 2)]:
        def proper(colours):
            colour = dict(zip(spokes, colours, strict=True))
            return all(colour[a] != colour[b] for star in family
                       for a, b in combinations(star, 2) if a & b)

        assert not any(map(proper, product(range(minimum - 1), repeat=3)))
        colours = next(filter(proper, product(range(minimum), repeat=3)))
        colour = dict(zip(spokes, colours, strict=True))
        blocks = [{colour[e] for e in star} for star in family]
        assert set.union(*blocks) == set(range(minimum))
        check_pairs(blocks, minimum)


def reject_overload(points, m, k, v):
    try:
        check_cover(points, m, k, v)
    except AssertionError as error:
        assert str(error) == "excess load"
        return
    raise AssertionError("malformed design accepted")


def main():
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    # The 2011 de Heer–Muir array and the unrestricted support at the density endpoint.
    check_cover(grid_points(5, [[2, 5, 2], [1, 5, 3], [5, 1, 3], [4, 1, 4]]), 15, 24, 81)
    scaled = grid_points(20, [[11] * 3] * 4)  # Denominator four
    support = set(map(frozenset, scaled))
    assert len(support) == 21 and sum(len(p) == 4 for p in support) == 9
    assert [sum(i in p for p in scaled) for i in range(15)] == [93] * 12 + [88] * 3
    check_cover(scaled, 15, 93, 312)
    pairs = 0
    for k in range(27, 51):
        v = bounds(k)[1]
        points = fifteen(k)
        check_cover(points, 15, k, v)
        pairs += comb(v, 2)
        assert bounds(k + 24)[1] == v + 81
        larger = fifteen(k + 24)
        assert all(sum(i in p for p in larger) - sum(i in p for p in points) == 24 for i in range(15))
        check_cover(larger, 15, k + 24, v + 81)
    assert pairs == 205170
    print("Fifteen blocks: 24 initial covers, 205170 pairs, and 24 replication steps passed.")
    types, step, rows = read_table()
    assert all(a & b for a in types for b in types)
    for k in range(17):
        check_cover(sixteen(types, step, rows, k), 16, k, bounds(k)[2])
    assert bounds(27) == (87, 90, 91) and 27 * 27 // 8 == 91
    b90 = check_cover(grid_points(6, [[3] * 3] * 4), 15, 27, 90)
    b91 = check_cover(sixteen(types, step, rows, 27), 16, 27, 91)
    assert check_pairs(b90, 90) + check_pairs(b91, 91) == 8100
    print("Capacity 27: 15 blocks at 90 points and 16 at 91, 8100 pairs after padding.")
    assert (13 * 344 // 4 + 1, *bounds(344)) == (1119, 1130, 1160, 1180)
    check_cover(fifteen(344), 15, 344, 1160)
    design = sixteen(types, step, rows, 344)
    check_cover(design[:1161], 16, 344, 1161)
    check_cover(design, 16, 344, 1180)
    print("Capacity 344: endpoints 1130, 1160, 1180. Checked covers at 1160, 1161 and 1180.")
    check_stars()
    from grid import checks
    checks()
    print("Theorem 2: recovered a permutation on all 15 labels and tested all 32,768 subset weights in each of three examples.")
    reject_overload(fifteen(49, (3, 3, 3)), 15, 49, 165)
    changed = [row[:] for row in rows]
    changed[11][0], changed[11][5] = changed[11][5], changed[11][0]
    reject_overload(sixteen(types, step, changed, 11), 16, 11, 36)
    print("Common palettes 3 and 2 passed. Repeated line and swapped row entries rejected.")


if __name__ == "__main__":
    main()
