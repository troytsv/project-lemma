"""Enumerate unmarked linear four-set families with a four-line pencil."""

import json
from itertools import combinations, permutations, product
from pathlib import Path


PETALS = tuple(range(1 + 3*i, 4 + 3*i) for i in range(4))
WORDS = tuple(product(range(3), repeat=4))
WORD_INDEX = {word: index for index, word in enumerate(WORDS)}
ADJACENCY = tuple(
    sum(1 << j for j, other in enumerate(WORDS[i+1:], i+1)
        if sum(a == b for a, b in zip(word, other)) == 1)
    for i, word in enumerate(WORDS)
)


def indices(mask):
    while mask:
        bit = mask & -mask
        yield bit.bit_length() - 1
        mask ^= bit


def cliques(size, candidates, chosen=0):
    if size == 0:
        yield chosen
        return
    for i in indices(candidates):
        yield from cliques(size-1, candidates & ADJACENCY[i], chosen | (1 << i))


def orbit(code):
    words = [WORDS[i] for i in indices(code)]
    for columns in permutations(range(4)):
        reordered = [tuple(word[c] for c in columns) for word in words]
        for symbols in product(tuple(permutations(range(3))), repeat=4):
            yield sum(1 << WORD_INDEX[tuple(row[d] for row, d in zip(symbols, word))]
                      for word in reordered)


def lines_from(code):
    pencil = [1 | sum(1 << x for x in petal) for petal in PETALS]
    return tuple(sorted(pencil + [
        sum(1 << petal[d] for petal, d in zip(PETALS, WORDS[i]))
        for i in indices(code)
    ]))


def marking(lines, center):
    petals = [tuple(x for x in indices(line) if x != center)
              for line in lines if line & (1 << center)]
    assert len(petals) == 4
    return sum(
        1 << WORD_INDEX[tuple(next(i for i, x in enumerate(petal) if line & (1 << x))
                              for petal in petals)]
        for line in lines if not line & (1 << center)
    )


def enumerate_with_pencil(line_count):
    all_codes = set(cliques(line_count-4, (1 << len(WORDS)) - 1))
    marked_class = {}
    for code in sorted(all_codes):
        if code in marked_class:
            continue
        conjugates = set(orbit(code))
        assert conjugates <= all_codes and conjugates.isdisjoint(marked_class)
        marked_class.update(dict.fromkeys(conjugates, code))

    unmarked = set()
    for code in sorted(set(marked_class.values())):
        lines = lines_from(code)
        assert len(set(lines)) == line_count
        assert all(line.bit_count() == 4 for line in lines)
        assert all((line & other).bit_count() == 1
                   for i, line in enumerate(lines) for other in lines[i+1:])
        centers = [x for x in range(13) if sum(bool(line & (1 << x)) for line in lines) == 4]
        assert marking(lines, 0) == code
        unmarked.add(min(marked_class[marking(lines, x)] for x in centers))
    print(f"{line_count} lines: {len(all_codes)} labeled codes, "
          f"{len(set(marked_class.values()))} marked classes, {len(unmarked)} unmarked classes")
    return sorted(lines_from(code) for code in unmarked)


def triangle_partitions(edges):
    if not edges:
        yield ()
        return
    a, b = min(edges)
    for c in sorted(y for x, y in edges if x == a and y != b):
        triangle = tuple(sorted((a, b, c)))
        pairs = set(combinations(triangle, 2))
        if pairs <= edges:
            for remainder in triangle_partitions(edges - pairs):
                yield tuple(sorted((triangle,) + remainder))


def enumerate_without_pencil(line_count):
    pairs = tuple((2*i, 2*i+1) for i in range(4))
    # For eight lines the pairs are degree-two points. For nine they are
    # the pairs of other lines sharing a degree-three point with line eight.
    fixed = pairs if line_count == 8 else tuple(pair + (8,) for pair in pairs)
    removed_edges = set(edge for point in fixed for edge in combinations(point, 2))
    edges = set(combinations(range(line_count), 2)) - removed_edges
    partitions = set(triangle_partitions(edges))
    remaining = set(partitions)
    families = []
    while remaining:
        representative = min(remaining)
        for pair_order in permutations(pairs):
            for reversals in product((False, True), repeat=4):
                relabel = [x for pair, reverse in zip(pair_order, reversals)
                           for x in (pair[::-1] if reverse else pair)]
                conjugate = tuple(sorted(tuple(sorted(relabel[x] for x in triangle))
                                         for triangle in representative))
                assert conjugate in partitions
                remaining.discard(conjugate)
        points = fixed + representative
        lines = tuple(sorted(sum(1 << i for i, point in enumerate(points) if x in point)
                             for x in range(line_count)))
        assert all(line.bit_count() == 4 for line in lines)
        assert all((line & other).bit_count() == 1
                   for i, line in enumerate(lines) for other in lines[i+1:])
        families.append(lines)
    print(f"{line_count} lines without a pencil: {len(partitions)} labeled triangle partitions, "
          f"{len(families)} classes under the normalizing permutations")
    return families


def enumerate_small_without_pencil(line_count):
    vertices = range(line_count)
    edges = tuple(combinations(vertices, 2))
    triangles = tuple(combinations(vertices, 3))
    triangle_index = {triangle: i for i, triangle in enumerate(triangles)}
    triangle_edges = [sum(1 << edges.index(edge) for edge in combinations(triangle, 2))
                      for triangle in triangles]
    triangle_vertices = [sum(1 << x for x in triangle) for triangle in triangles]
    occupied_baseline = len(edges) + line_count * (5-line_count)

    def pack(start, chosen, edges_used, degrees):
        size = chosen.bit_count()
        if min(degrees) >= line_count - 5:
            yield chosen
        if size == 15 - occupied_baseline:
            return
        for i in range(start, len(triangles)):
            if not edges_used & triangle_edges[i]:
                updated = [degree + bool(triangle_vertices[i] & (1 << x))
                           for x, degree in enumerate(degrees)]
                yield from pack(i+1, chosen | (1 << i), edges_used | triangle_edges[i], updated)

    remaining = set(pack(0, 0, 0, [0] * line_count))
    labeled_count = len(remaining)
    families = []
    while remaining:
        representative = min(remaining)
        packing = [triangles[i] for i in indices(representative)]
        for relabel in permutations(vertices):
            conjugate = sum(1 << triangle_index[tuple(sorted(relabel[x] for x in triangle))]
                            for triangle in packing)
            remaining.discard(conjugate)
        covered = {edge for triangle in packing for edge in combinations(triangle, 2)}
        points = packing + [edge for edge in edges if edge not in covered]
        for x in vertices:
            points.extend([(x,)] * (4 - sum(x in point for point in points)))
        lines = tuple(sorted(sum(1 << i for i, point in enumerate(points) if x in point)
                             for x in vertices))
        assert len(points) <= 15 and all(line.bit_count() == 4 for line in lines)
        assert all((line & other).bit_count() == 1
                   for i, line in enumerate(lines) for other in lines[i+1:])
        families.append(lines)
    print(f"{line_count} lines without a pencil: {labeled_count} labeled packings, "
          f"{len(families)} classes")
    return families


if __name__ == "__main__":
    for count, name in ((10, "ten"), (9, "nine"), (8, "eight"),
                        (7, "seven"), (6, "six"), (5, "five")):
        families = enumerate_with_pencil(count)
        if count < 8:
            families.extend(enumerate_small_without_pencil(count))
        elif count != 10:
            special = enumerate_without_pencil(count)
            # A single class with a fixed normalization is certainly one
            # class when the normalization is forgotten.
            assert len(special) == 1
            families.extend(special)
        output = Path(__file__).with_name(f"{name}_line_representatives.json")
        output.write_text("[\n" + ",\n".join("  " + json.dumps(row) for row in families) + "\n]\n",
                          encoding="utf-8")
