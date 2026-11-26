"""Generate the certificate for the orbit search for ten singleton rows beside five doubled types."""
import argparse
import itertools
import json
import time
from pathlib import Path


def perms(core, fixed=()):
    """Enumerate block permutations preserving the unordered set of doubled rows."""
    def signatures(rows):
        return [sum(((mask >> i) & 1) << j for j, mask in enumerate(rows))
                for i in range(15)]

    source = signatures((*core, *fixed))
    groups = {s: [i for i in range(15) if source[i] == s] for s in source}
    for rows in itertools.permutations(core):
        target = signatures((*rows, *fixed))
        if sorted(source) != sorted(target):
            continue
        options = []
        for signature, group in groups.items():
            image = [i for i in range(15) if target[i] == signature]
            options.append([dict(zip(group, perm)) for perm in itertools.permutations(image)])
        for cells in itertools.product(*options):
            merged = {i: j for mapping in cells for i, j in mapping.items()}
            yield tuple(merged[i] for i in range(15))


def solve(core, goal, seconds=40):
    def excess(a, b):
        return (a & b).bit_count() - 1

    def image(mask, permutation):
        return sum(1 << permutation[i] for i in range(15) if (mask >> i) & 1)

    masks = [m for m in range(1 << 15) if m.bit_count() == 4 and m not in core
             and all(m & t for t in core) and 2 * sum(excess(m, t) for t in core) <= 5]
    index = {m: i for i, m in enumerate(masks)}
    coordinates = list(perms(core))
    actions = [tuple(index[image(m, perm)] for m in masks) for perm in coordinates]
    coordinates_of = dict(zip(actions, coordinates))
    costs = [[excess(m, t) for t in core] for m in masks]
    base_cost = [2 * sum(row) for row in costs]
    pair = [[excess(m, t) for t in masks] for m in masks]
    initial_load = [2 * sum((m >> i) & 1 for m in core) for i in range(15)]
    nodes, witnesses_used, witness_ids = [], [], {}
    start = time.process_time()

    def emit(kind, **fields):
        nodes.append(dict(kind=kind, **fields))
        return len(nodes) - 1

    def visit(chosen, pool, group, room, loads, need):
        if time.process_time() - start > seconds:
            raise TimeoutError("search exceeded its CPU budget")
        if need == 0:
            raise ValueError(f"feasible packing of masks: {[masks[i] for i in chosen]}")

        remaining = {i: 5 - base_cost[i] - sum(pair[i][t] for t in chosen) for i in pool}
        charges = {}
        for i in pool:
            row = costs[i] + [pair[i][t] for t in chosen]
            if min(row) < 0 or any(cost > budget for cost, budget in zip(row, room)):
                continue
            if remaining[i] < 0 or any(v == 12 and (masks[i] >> j) & 1
                                       for j, v in enumerate(loads)):
                continue
            charges[i] = row
        live = sorted(charges)
        if len(live) < need:
            return emit("count", kept=live, chosen=chosen)

        def incompatible(i, j):
            overlap = pair[i][j]
            if overlap < 0 or overlap > min(remaining[i], remaining[j]):
                return True
            if any(a + b > v for a, b, v in zip(charges[i], charges[j], room)):
                return True
            return any(v == 11 and ((masks[i] & masks[j]) >> k) & 1
                       for k, v in enumerate(loads))

        graph = {i: set() for i in live}
        for i, j in itertools.combinations(live, 2):
            if incompatible(i, j):
                graph[i].add(j)
                graph[j].add(i)

        # Each bin is a pairwise incompatible group and can supply at most one row.
        bins = []
        for i in sorted(live, key=lambda i: len(graph[i])):
            for bucket in bins:
                if bucket <= graph[i]:
                    bucket.add(i)
                    break
            else:
                bins.append({i})
        if len(bins) < need:
            return emit("color", kept=live, bins=[sorted(b) for b in bins], chosen=chosen)

        orbits, seen = {}, set()
        for i in live:
            if i not in seen:
                orbit = {g[i] for g in group}
                if not orbit <= charges.keys():
                    raise ValueError("stabilizer leaves the live pool")
                seen.update(orbit)
                orbits[i] = orbit
        pick = max(orbits, key=lambda j: (len(orbits[j]), len(graph[j]), sum(charges[j])))
        orbit = orbits[pick]
        no = visit(chosen, [j for j in live if j not in orbit], group, room, loads, need)
        new_room = [q - w for q, w in zip(room, charges[pick])] + [remaining[pick]]
        new_loads = [v + ((masks[pick] >> k) & 1) for k, v in enumerate(loads)]
        yes = visit(chosen + [pick], [j for j in live if j != pick and j not in graph[pick]],
                    [g for g in group if g[pick] == pick], new_room, new_loads, need - 1)
        transports = []
        for j in sorted(orbit):
            action = next(g for g in group if g[j] == pick)
            perm = coordinates_of[action]
            if perm not in witness_ids:
                witness_ids[perm] = len(witnesses_used)
                witnesses_used.append(perm)
            transports.append([j, witness_ids[perm]])
        return emit("split", kept=live, pick=pick, witnesses=transports, no=no, yes=yes, chosen=chosen)

    visit([], list(range(len(masks))), actions, [2] * len(core), initial_load, goal)
    return dict(core=core, goal=goal, patterns=masks, permutations=witnesses_used, nodes=nodes)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("certificate", type=Path)
    args = parser.parse_args()
    certificate = solve([15, 113, 897, 1170, 7169], 10)
    args.certificate.write_text(json.dumps(certificate, separators=(",", ":")) + "\n", encoding="utf-8")
    print(f"Generated {len(certificate['nodes'])} nodes with {len(certificate['permutations'])} transports.")
