"""Check the finite affine-plane facts used in the residual-capacity proof."""

import json
import sys
from itertools import combinations, product
from pathlib import Path

CATALOGUE = Path(__file__).resolve().parents[1] / "enumeration"
sys.path.insert(0, str(CATALOGUE))
from check_catalogues import incidence_data, isomorphic


POINTS = tuple(product(range(3), repeat=2))
DIRECTIONS = ((1, 0), (0, 1), (1, 1), (1, 2))
LINES = tuple(frozenset((x, y) for x, y in POINTS if (a*x+b*y) % 3 == c)
              for (a, b), c in product(DIRECTIONS, range(3)))


def pencil(point):
    return frozenset(i for i, line in enumerate(LINES) if point in line)


def catalogue_rows(name):
    raw = json.loads((CATALOGUE / f"{name}_line_representatives.json").read_bytes())
    for row in raw:
        yield [frozenset(i for i in range(15) if mask & (1 << i)) for mask in row]


def check_punctures(count, name):
    expected_row = 4 if count == 7 else 3
    for deleted in combinations(POINTS, 9-count):
        surviving = set(POINTS) - set(deleted)
        core = [pencil(point) for point in POINTS if point in surviving]
        ordinary = set().union(*core)
        assert ordinary == set(range(12))
        data = incidence_data(core)
        matches = [i+1 for i, row in enumerate(catalogue_rows(name))
                   if isomorphic(data, incidence_data(row))]
        assert matches == [expected_row]
        parallel_classes = {frozenset(range(3*d, 3*d+3)) for d in range(4)}
        if count < 8:
            exceptional = [sample for sample in combinations(ordinary, 3)
                           if frozenset(sample) not in parallel_classes
                           and surviving <= set().union(*(LINES[i] for i in sample))]
            assert len(exceptional) == 4
            assert all(sum(len(LINES[i] & surviving) for i in sample) == count+2
                       for sample in exceptional)
            continue
        proper_pencils = {pencil(point) for point in surviving}
        assert all(any(len(LINES[i] & surviving) == 3 for i in lines)
                   for lines in parallel_classes)
        for size in range(1, 5):
            for sample in combinations(ordinary, size):
                lines = frozenset(sample)
                if not surviving <= set().union(*(LINES[i] for i in lines)):
                    continue
                assert size >= 3
                if size == 3:
                    assert lines in parallel_classes
                    continue
                if lines in proper_pencils:
                    continue
                for active_size in (3, 4):
                    for active in combinations(range(4), active_size):
                        if not all(lines & set(range(3*d, 3*d+3)) for d in active):
                            continue
                        assert count == 8
                        missing, = deleted
                        if lines != pencil(missing):
                            assert active_size == 3
                            assert {i//3 for i in lines} == set(active)
                            assert not (lines & pencil(missing))
    print(f"{count} affine core verified against catalogue row {expected_row}; all deletions tested")


if __name__ == "__main__":
    for count, name in ((9, "nine"), (8, "eight"), (7, "seven")):
        check_punctures(count, name)
