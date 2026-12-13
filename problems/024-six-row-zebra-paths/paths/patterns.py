"""Reconstruct the five variable routes of Section 6 using only the prescribed ends."""
import json
from itertools import combinations, islice
from pathlib import Path

# Rows A,C,D,F with the left column of the strip numbered 0.
SQUARES = [(r, j) for r in (0, 2, 3, 5) for j in range(12)]
TERMINALS = [
    ((2, 2), (0, 11)), ((5, 0), (2, 10)), ((3, 1), (5, 10)),
    ((5, 1), (2, 11)), ((2, 1), (0, 10)),
]


def read_routes(edges):
    neighbors = {cell: set() for cell in SQUARES}
    for a, b in edges:
        neighbors[a].add(b)
        neighbors[b].add(a)
    seen = set()
    result = []
    for start, end in TERMINALS:
        here = start
        path = []
        while here not in seen:
            seen.add(here)
            path.append(here)
            if here == end:
                break
            options = neighbors[here] - seen
            if len(options) != 1:
                return None
            here, = options
        if path[-1] != end:
            return None
        result.append(tuple(path))
    if len(seen) == len(SQUARES):
        return tuple(result)  # No unused cycle.
    return None


def search(undecided, demand, chosen):
    while True:
        incident = {cell: set() for cell in SQUARES}
        for edge in undecided:
            for cell in edge:
                incident[cell].add(edge)
        take, drop = set(), set()
        for cell, options in incident.items():
            if not 0 <= demand[cell] <= len(options):
                return
            if demand[cell] == 0:
                drop.update(options)
            elif demand[cell] == len(options):
                take.update(options)
        if take & drop:
            return
        if not take and not drop:
            break
        for a, b in take:
            demand[a] -= 1
            demand[b] -= 1
        undecided -= take | drop
        chosen.update(take)

    if not undecided:
        plan = read_routes(chosen)
        if plan is not None:
            yield plan
        return
    cell = min((c for c in SQUARES if incident[c]), key=lambda c: len(incident[c]))
    options = incident[cell]
    for subset in combinations(sorted(options), demand[cell]):
        yield from search(undecided - (options - set(subset)), demand.copy(), chosen.copy())


def main():
    edges = {(a, b) for a, b in combinations(SQUARES, 2)
             if (a[0]-b[0])**2 + (a[1]-b[1])**2 == 13}
    ends = {cell for pair in TERMINALS for cell in pair}
    demand = {c: 1 if c in ends else 2 for c in SQUARES}
    recovered = set(islice(search(edges, demand, set()), 136))
    data = json.loads(Path(__file__).with_name('alternatives.json').read_bytes())
    listed = {tuple(tuple(map(tuple, path)) for path in plan) for plan in data}
    if len(recovered) != 136 or recovered != listed or len(data) != 136:
        raise ValueError("route list disagrees with the graph search")
    print("Recovered 136 distinct plans on 48 squares. All listed choices matched.")


if __name__ == '__main__':
    main()
