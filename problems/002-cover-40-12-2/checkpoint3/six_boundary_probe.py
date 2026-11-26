"""Measure a combined low/high orbit tree for exact six doubled types.

Conventional experiment. Reuses the coordinate-automorphism generator from
five_core_packing.py. Counts nodes and leaf predicates instead of exporting a tree.
"""

import argparse
from collections import Counter
from itertools import combinations
import json
from pathlib import Path
from time import process_time

from five_core_packing import perms

CATALOGUE = Path(__file__).resolve().parent.parent / "checkpoint2" / "enumeration"
FOURS = [sum(1 << i for i in xs) for xs in combinations(range(15), 4)]
FIVES = [sum(1 << i for i in xs) for xs in combinations(range(15), 5)]


def hit(a, b):
    return (a & b).bit_count()


def missing_coordinates(a, b):
    return (a & ~b).bit_length() - 1, (b & ~a).bit_length() - 1


def light_failure(types, core, loads):
    for a, b in combinations(types, 2):
        if hit(a, b) != 3:
            continue
        i, j = missing_coordinates(a, b)
        limit = 2 if a in core or b in core else 4
        if max(loads[i], loads[j]) > limit:
            return "light-load"
        if any(mask >> i & 1 and mask >> j & 1 for mask in types):
            return "light-pair"
    return None


def high_failure(loads, rooms, check_avoidance):
    types = list(rooms)
    high = [m for m in FIVES if all(0 < hit(m, t) <= 1 + rooms[t] for t in types)
            and all(loads[i] < 12 for i in range(15) if m >> i & 1)]
    if not high:
        return "no-high-mask"
    if any(room and all(hit(m, t) == 1 for m in high) for t, room in rooms.items()):
        return "unpayable-low-excess"
    covered = 0
    common = (1 << 15) - 1
    for m in high:
        covered |= m
        common &= m
    if check_avoidance and common:
        return "forced-high-coordinate"
    if any(loads[i] < 12 and not (covered >> i & 1) for i in range(15)):
        return "uncovered-coordinate"
    return None


def run(core, target, boundary, allow_light, check_avoidance, stop, emit=None, fixed=()):
    anchors = [*core, *fixed]
    physical = [*core, *core, *fixed]
    if any(hit(s,t) != 1 for s in fixed for t in anchors if t != s):
        raise ValueError("the fixed singleton rows must be linear with all prescribed rows")
    if len(set(anchors)) != len(anchors):
        raise ValueError("prescribed types must be distinct")
    masks = sorted(m for m in FOURS if m not in anchors and all(hit(m, t) for t in anchors)
                   and 2 * sum(hit(m, t) - 1 for t in core) <= 5)
    index = {m: i for i, m in enumerate(masks)}
    coordinates = list(perms(core, fixed))
    actions = [tuple(index[sum(1 << g[i] for i in range(15) if m >> i & 1)]
                     for m in masks) for g in coordinates]
    action_coordinates = dict(zip(actions, coordinates))
    pair = [[hit(a, b) - 1 for b in masks] for a in masks]
    anchor_cost = [[hit(m, t) - 1 for t in anchors] for m in masks]
    charges = [sum(row) + sum(row[:len(core)]) for row in anchor_cost]
    fixed_loads = [sum((m >> i) & 1 for m in physical) for i in range(15)]
    counts = Counter()
    survivors = []

    def visit(chosen, pool, group, room, loads, matched):
        counts["nodes"] += 1
        if process_time() > stop:
            raise TimeoutError
        types = anchors + [masks[i] for i in chosen]
        slots = {i: anchor_cost[i] + [pair[i][j] for j in chosen] for i in pool}
        remaining = {i: 5 - charges[i] - sum(pair[i][j] for j in chosen) for i in pool}
        live = [i for i in pool if remaining[i] >= 0 and min(slots[i]) >= 0
                and all(e <= r for e, r in zip(slots[i], room))
                and sum(e == 2 for e in slots[i]) <= 1
                and not any(e == 2 and old for e, old in zip(slots[i], matched))
                and all(v < 12 for j, v in enumerate(loads) if masks[i] >> j & 1)]
        need = target - len(chosen)
        def output(kind, **fields):
            if emit is not None:
                return emit(masks, chosen, pool, live, kind, fields)
            return None
        if need == 0:
            if not boundary or live:
                survivors.append((chosen, "live-ninth" if boundary else "target"))
                return
            failure = light_failure(types, core, loads) if allow_light else None
            failure = failure or high_failure(loads, dict(zip(types, room)), check_avoidance)
            if failure:
                counts[failure] += 1
            else:
                survivors.append((chosen, "boundary"))
            return output("boundary")
        if len(live) < need:
            counts["count"] += 1
            return output("count")

        def incompatible(i, j):
            e = pair[i][j]
            if e < 0 or e > min(remaining[i], remaining[j]):
                return True
            if e == 2 and (2 in slots[i] or 2 in slots[j]):
                return True
            if any(a + b > r or a == b == 2 for a, b, r in zip(slots[i], slots[j], room)):
                return True
            common = masks[i] & masks[j]
            return any(v == 11 and common >> k & 1 for k, v in enumerate(loads))

        graph = {i: set() for i in live}
        for i, j in combinations(live, 2):
            if incompatible(i, j):
                graph[i].add(j)
                graph[j].add(i)
        bins = []
        for i in sorted(live, key=lambda p: len(graph[p])):
            for bucket in bins:
                if bucket <= graph[i]:
                    bucket.add(i)
                    break
            else:
                bins.append({i})
        if len(bins) < need:
            counts["color"] += 1
            return output("color", bins=bins)
        seen = set()
        orbits = {}
        for i in live:
            if i not in seen:
                orbit = {g[i] for g in group}
                if not orbit <= set(live):
                    raise ValueError("orbit escaped the live pool")
                seen.update(orbit)
                orbits[i] = orbit
        pick = max(orbits, key=lambda i: (len(orbits[i]), len(graph[i]), sum(slots[i])))
        orbit = orbits[pick]
        counts["split"] += 1
        left = visit(chosen, [j for j in live if j not in orbit], group, room, loads, matched)
        new_loads = [v + (masks[pick] >> k & 1) for k, v in enumerate(loads)]
        new_room = [r - e for r, e in zip(room, slots[pick])] + [remaining[pick]]
        new_matches = [old or e == 2 for old, e in zip(matched, slots[pick])] + [2 in slots[pick]]
        right = visit(chosen + [pick], [j for j in live if j != pick and j not in graph[pick]],
              [g for g in group if g[pick] == pick], new_room, new_loads, new_matches)
        if emit is not None:
            moves = [(j, action_coordinates[next(g for g in group if g[j] == pick)])
                     for j in sorted(orbit)]
            return output("split", left=left, right=right, pick=pick, moves=moves)

    visit([], list(range(len(masks))), actions, [2] * len(core) + [5] * len(fixed),
          fixed_loads, [False] * len(anchors))
    return {"masks": len(masks), "automorphisms": len(actions), "stats": dict(counts),
            "survivors": [([masks[i] for i in chosen], why) for chosen, why in survivors]}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--representative", type=int, default=1, choices=(1, 2, 3))
    parser.add_argument("--seconds", type=float, default=30)
    args = parser.parse_args()
    if not 0 < args.seconds <= 45:
        parser.error("--seconds must be positive and at most 45")
    core = json.loads((CATALOGUE / "six_line_representatives.json").read_text())[args.representative - 1]
    start = process_time()
    stop = start + args.seconds
    modes = [("low21", 9, False, False, True),
             ("combined-basic", 8, True, False, True),
             ("combined-light", 8, True, True, True)]
    if args.representative == 3:
        modes.append(("control-omit-avoidance", 8, True, False, False))
    for name, target, boundary, light, check_avoidance in modes:
        before = process_time()
        try:
            result = run(core, target, boundary, light, check_avoidance, stop)
        except TimeoutError:
            print(json.dumps({"mode": name, "status": "timeout", "cpu": process_time() - start}))
            break
        print(json.dumps({"mode": name, "cpu": process_time() - before, **result}))


if __name__ == "__main__":
    main()
