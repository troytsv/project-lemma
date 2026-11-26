"""Reconstruct the pair covers and verify the generators of the family."""

import json
from itertools import combinations
from math import comb
from pathlib import Path
from time import process_time


def require(condition, message):
    if not condition:
        raise ValueError(message)


def verify_cover(blocks, points, size, count):
    require(len(set(map(frozenset, blocks))) == len(blocks) == count, "block count")
    require(all(block <= points and len(block) == size for block in blocks), "block size")
    covered = {pair for block in blocks for pair in combinations(sorted(block), 2)}
    require(len(covered) == comb(len(points), 2), "some pair is missing")
    print(f"C({len(points)},{size},2) <= {count}: {len(covered)} pairs")


def verify_small_covers():
    # The twelve affine lines on the nine old points, labeled 3*x+y.
    triples = [{3*x + (m*x+b) % 3 for x in range(3)}
               for m in range(3) for b in range(3)]
    triples.extend({3*x + y for y in range(3)} for x in range(3))
    triples.extend({9, x, x+1} for x in range(0, 8, 2))
    triples.append({0, 8, 9})
    verify_cover(triples, set(range(10)), 3, 17)

    # La Jolla Covering Repository (20,6,2), simulated annealing.
    lines = """
    1 4 5 6 8 13
    4 5 6 9 11 16
    1 7 10 11 12 16
    2 4 5 12 14 17
    8 9 10 13 15 17
    2 6 9 10 14 18
    4 5 7 14 15 18
    1 2 3 11 15 19
    3 13 14 15 16 19
    3 6 7 9 17 19
    3 8 12 13 18 19
    1 8 11 13 14 20
    1 6 9 12 15 20
    2 7 8 13 16 20
    1 11 16 17 18 20
    3 4 5 10 19 20
    """
    blocks = [set(map(int, line.split())) for line in lines.strip().splitlines()]
    verify_cover(blocks, set(range(1, 21)), 6, 16)
    doubled = [{2*p-1+copy for p in block for copy in (0, 1)} for block in blocks]
    verify_cover(doubled, set(range(1, 41)), 12, 16)


def verify_family_seeds():
    data = json.loads(Path(__file__).with_name("common-support.json").read_text())
    coordinates = set(range(1, 16))
    require(data["block_count"] == len(coordinates), "coordinate count")
    types = [frozenset(row["coordinates"]) for row in data["types"]]
    require(len(set(types)) == len(types), "duplicate types")
    require(all(t and t <= coordinates for t in types), "invalid type")
    require(all(a & b for a, b in combinations(types, 2)), "disjoint types")
    rows = [row["multiplicities"] for row in data["types"]]
    require(all(len(row) == 3 for row in rows), "multiplicity column count")
    require(all(type(m) is int and m >= 0 for row in rows for m in row), "bad multiplicity")
    columns = dict(zip((3, 5, 7), zip(*rows)))
    columns[6] = tuple(2*m for m in columns[3])
    for n, multiplicities in sorted(columns.items()):
        memberships = [t for t, m in zip(types, multiplicities) for _ in range(m)]
        require(len(memberships) == 10*n, f"wrong number of points at n={n}")
        points = set(range(10*n))
        blocks = [{p for p, t in enumerate(memberships) if i in t}
                  for i in sorted(coordinates)]
        require(all(len(block) <= 3*n for block in blocks), f"overload at n={n}")
        for block in blocks:
            block.update(sorted(points - block)[:3*n-len(block)])
        verify_cover(blocks, points, 3*n, 15)


if __name__ == "__main__":
    started = process_time()
    verify_small_covers()
    verify_family_seeds()
    print("Pairwise-intersecting support allows adding the n=3 column to each base n=5,6,7.")
    print(f"Verifier process CPU seconds: {process_time() - started:.6f}")
