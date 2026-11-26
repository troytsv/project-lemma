"""Check the catalogues without using the generator's orbit calculations."""

import json
from itertools import combinations, product
from pathlib import Path


def line_sets(code):
    pencil = [frozenset((0, 1+3*i, 2+3*i, 3+3*i)) for i in range(4)]
    return pencil + [frozenset(1+3*i+d for i, d in enumerate(word)) for word in code]


def incidence_data(lines):
    degrees = {x: sum(x in line for line in lines) for x in set().union(*lines)}
    fingerprints = [tuple(sorted(degrees[x] for x in line)) for line in lines]
    shared_points = {(i, j): next(iter(a & b)) for i, a in enumerate(lines)
                     for j, b in enumerate(lines) if i != j}
    return fingerprints, shared_points


def isomorphic(left, right):
    left_prints, left_points = left
    right_prints, right_points = right

    def extend(images, point_map):
        i = len(images)
        if i == len(left_prints):
            return True
        for j, fingerprint in enumerate(right_prints):
            if j in images or left_prints[i] != fingerprint:
                continue
            updated = point_map.copy()
            for k, image in enumerate(images):
                x, y = left_points[i, k], right_points[j, image]
                if x in updated and updated[x] != y or x not in updated and y in updated.values():
                    break
                updated[x] = y
            else:
                if extend(images + (j,), updated):
                    return True
        return False

    # Private points are forced in number on every line by uniformity.
    return extend((), {})


def compatible(a, b):
    return sum(x == y for x, y in zip(a, b)) == 1


def unmarked_completions(line_count):
    # Dual coordinates cover the remaining edges, one pair or triangle at a time.
    def cover(remaining, points, degrees):
        if not remaining:
            private = [(x,) for x, degree in enumerate(degrees) for _ in range(4-degree)]
            packed = points + private
            if len(packed) <= 15:
                yield [frozenset(i for i, point in enumerate(packed) if x in point)
                       for x in range(line_count)]
            return
        a, b = min(remaining)
        choices = [(a, b)] + [(a, b, c) for c in range(b+1, line_count)
                               if (a, c) in remaining and (b, c) in remaining]
        for point in choices:
            updated = tuple(degree + (x in point) for x, degree in enumerate(degrees))
            unused = remaining - set(combinations(point, 2))
            residual = [0] * line_count
            for x, y in unused:
                residual[x] += 1
                residual[y] += 1
            if all(degree + (left+1)//2 <= 4 for degree, left in zip(updated, residual)):
                yield from cover(unused, points + [point], updated)

    yield from cover(set(combinations(range(line_count), 2)), [], (0,) * line_count)


def check(line_count, name):
    path = Path(__file__).with_name(f"{name}_line_representatives.json")
    rows = json.loads(path.read_text(encoding="utf-8"))
    catalogue = []
    for row in rows:
        assert len(row) == line_count and len(set(row)) == line_count
        assert all(type(mask) is int and 0 < mask < (1 << 15) for mask in row)
        lines = [frozenset(i for i in range(15) if mask & (1 << i)) for mask in row]
        assert all(len(line) == 4 for line in lines)
        assert all(len(a & b) == 1 for a, b in combinations(lines, 2))
        catalogue.append(incidence_data(lines))
    assert all(not isomorphic(a, b) for a, b in combinations(catalogue, 2))

    # Any ordered pair of transversals can be relabeled to this pair.
    anchors = ((0, 0, 0, 0), (0, 1, 1, 1))[:min(2, line_count-4)]
    candidates = [word for word in product(range(3), repeat=4)
                  if all(compatible(anchor, word) for anchor in anchors)]
    found = [0] * len(rows)

    def match(lines, counts):
        data = incidence_data(lines)
        matches = [i for i, sample in enumerate(catalogue) if isomorphic(data, sample)]
        assert len(matches) == 1
        counts[matches[0]] += 1

    for rest in combinations(candidates, line_count-4-len(anchors)):
        if all(compatible(a, b) for a, b in combinations(rest, 2)):
            match(line_sets(anchors + rest), found)
    no_pencil = [0] * len(rows)
    for lines in unmarked_completions(line_count):
        match(lines, no_pencil)
    assert all(a + b for a, b in zip(found, no_pencil))
    print(f"{line_count} lines, independently checked: {found} pencil, "
          f"{no_pencil} without pencil")


if __name__ == "__main__":
    for count, name in ((10, "ten"), (9, "nine"), (8, "eight"),
                        (7, "seven"), (6, "six"), (5, "five")):
        check(count, name)
