"""Generate all possible induced disjointness cycles, up to physical relabelling."""

from collections import Counter
from itertools import combinations

POINTS = (1 << 15) - 1


def subsets_of_three(block):
    points = [p for p in range(15) if block >> p & 1]
    return [sum(1 << p for p in t) for t in combinations(points, 3)]


def point_histories(blocks):
    return tuple(sorted(sum(((block >> p) & 1) << i for i, block in enumerate(blocks))
                        for p in range(15)))


def cycle_key(cycle):
    return min(point_histories(order[i:] + order[:i])
               for order in (cycle, cycle[::-1]) for i in range(len(cycle)))


def least_representative(block, cells):
    # In each cell, choose the lowest labelled points. Cell permutations fix
    # every earlier block setwise, including their order along the path.
    for cell in cells:
        chosen = block & cell
        if (cell & ~chosen) & ((1 << chosen.bit_length()) - 1):
            return False
    return True


def enumerate_paths():
    first, second = 63, 63 << 6
    cycles = {}
    counts = Counter()
    raw_closures = Counter()
    seven_paths = []

    def visit(path, cells):
        counts[len(path)] += 1
        if len(path) == 7:
            seven_paths.append(path)
        forced = POINTS ^ (path[-1] | path[-2])
        for triple in subsets_of_three(path[-2]):
            block = forced | triple
            if block in path or not least_representative(block, cells):
                continue
            if any((b & block).bit_count() not in (2, 3) for b in path[1:-2]):
                continue
            if any((b & c & block).bit_count() >= 3 for b, c in combinations(path[:-1], 2)):
                continue
            intersection = (block & first).bit_count()
            extended = path + (block,)
            if intersection == 0:
                raw_closures[len(extended)] += 1
                cycles.setdefault(cycle_key(extended), extended)
            elif intersection in (2, 3):
                refined = [piece for cell in cells for piece in (cell & block, cell & ~block)
                           if piece]
                visit(extended, refined)

    visit((first, second), [first, second, POINTS ^ (first | second)])
    return cycles, counts, raw_closures, seven_paths
