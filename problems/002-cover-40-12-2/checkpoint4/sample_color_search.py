"""Conventional bounded coloring search for exact twenty-low-row samples."""

import argparse
from dataclasses import asdict, dataclass
from itertools import combinations
import json
from pathlib import Path
from time import process_time

from check_sample_pair_controls import fits
from mixed_marked_probe import LAYOUTS


FOUR = (
    (212, 263, 537, 1121, 170), (170, 212, 537, 1121, 263),
    (269, 534, 1066, 2097, 195), (195, 534, 1066, 2097, 269),
)
CASES = tuple((d, rows) for d in (4, 3, 2) for rows in (FOUR if d == 4 else LAYOUTS[2:]))
MASKS = tuple(sorted(sum(1 << j for j in columns) for columns in combinations(range(15), 4)))


class SearchLimit(Exception):
    pass


@dataclass
class Stats:
    candidates: int = 0
    nodes: int = 0
    leaves: int = 0
    max_depth: int = 0
    branch_nodes: int = 0
    max_branch_width: int = 0
    preparation_seconds: float = 0.0


def indices(bits):
    while bits:
        first = bits & -bits
        yield first.bit_length() - 1
        bits ^= first


def greedy_classes(pool, graph):
    """Partition pool into classes whose members have no compatibility edges."""
    classes = []
    while pool:
        choices = pool
        group = 0
        while choices:
            first = choices & -choices
            j = first.bit_length() - 1
            pool ^= first
            group |= first
            choices &= pool & ~graph[j]
        classes.append(group)
    return classes


class SampleSearch:
    def __init__(self, fixed, doubles, target, deadline):
        self.fixed = fixed
        self.doubles = doubles
        self.target = target
        self.deadline = deadline
        self.stats = Stats()

    def check_time(self):
        if process_time() >= self.deadline:
            raise SearchLimit

    def prepare(self, universe):
        self.check_time()
        candidates = tuple(m for m in universe if m not in self.fixed
                           and fits(self.fixed, self.doubles, (m,)))
        n = len(candidates)
        self.stats.candidates = n
        self.candidates = candidates
        self.rows = candidates + self.fixed
        self.fixed_ids = tuple(range(n, n + len(self.fixed)))
        self.weights = tuple(1 + (m in self.doubles) for m in self.fixed)
        self.edges = [0] * n
        for i, a in enumerate(candidates):
            self.check_time()
            for j in range(i + 1, n):
                if fits(self.fixed, self.doubles, (a, candidates[j])):
                    self.edges[i] |= 1 << j
                    self.edges[j] |= 1 << i
        self.costs = [[max(0, (a & b).bit_count() - 1) for b in candidates] for a in self.rows]
        self.over_cost = [
            tuple(sum(1 << j for j, cost in enumerate(row) if cost > bound) for bound in range(4))
            for row in self.costs
        ]
        self.initial_room = [8 - sum(w * ((a & b).bit_count() - 1)
                                for w, b in zip(self.weights, self.fixed)) - (3 if i < n else 0)
                             for i, a in enumerate(self.rows)]
        self.column_members = tuple(
            sum(1 << j for j, row in enumerate(candidates) if row & (1 << col))
            for col in range(15)
        )
        self.check_time()

    def next_room(self, room, chosen):
        result = [left - row[chosen] for left, row in zip(room, self.costs)]
        result[chosen] = room[chosen]
        return result

    def matched_prefix(self, selected, pool):
        """Filter candidates against all existing triple partners and light-column bounds."""
        partnered = set()
        rows = tuple(self.rows[i] for i in selected)
        weights = self.weights + (1,) * (len(selected) - len(self.fixed))
        loads = [sum(w for row, w in zip(rows, weights) if row & (1 << col)) for col in range(15)]
        for col, load in enumerate(loads):
            if load > 12:
                return 0, 0, False
            if load == 12:
                pool &= ~self.column_members[col]
        for i, j in combinations(range(len(rows)), 2):
            a, b = rows[i], rows[j]
            shared = a & b
            if shared.bit_count() != 3:
                continue
            if selected[i] in partnered or selected[j] in partnered:
                return 0, 0, False
            partnered.update((selected[i], selected[j]))
            left, right = a ^ shared, b ^ shared
            if any(row & left and row & right for row in rows):
                return 0, 0, False
            pivot_charge = 2 * sum(w for row, w in zip(rows, weights) if row & shared == shared)
            for col in (left, right):
                available = 8 - pivot_charge - loads[col.bit_length() - 1]
                if available < 0:
                    return 0, 0, False
                pool &= sum(
                    1 << v for v in indices(pool)
                    if not (self.candidates[v] & left and self.candidates[v] & right)
                    and (int(bool(self.candidates[v] & col)) +
                         2 * int(self.candidates[v] & shared == shared)) <= available
                )
        seen = 0
        for axis in selected:
            triple = pool & self.over_cost[axis][1]
            pool &= ~(triple if axis in partnered else triple & seen)
            seen |= triple
        return pool, seen & pool, True

    def compatibility_graph(self, pool, attached, selected, room):
        """Remove edges which cannot coexist with the selected rows."""
        graph = self.edges.copy()
        for axis in selected:
            attached_here = pool & self.over_cost[axis][1]
            for j in indices(attached_here):
                graph[j] &= ~attached_here
        for j in indices(attached):
            extra_triples = self.over_cost[j][1]
            for other in indices(pool & extra_triples):
                graph[other] &= ~(1 << j)
            graph[j] &= ~extra_triples
        for j in indices(pool):
            if room[j] < 2:
                too_expensive = self.over_cost[j][room[j]]
                for other in indices(pool & graph[j] & too_expensive):
                    graph[other] &= ~(1 << j)
                graph[j] &= ~too_expensive
        for axis in selected:
            if 0 < room[axis] < 4:
                for j in indices(pool & self.over_cost[axis][0]):
                    left = room[axis] - self.costs[axis][j]
                    graph[j] &= ~self.over_cost[axis][left]
        return graph

    def branch_pool(self, pool, graph, selected, room, needed):
        """Find a small set that must contain at least one member of any solution."""
        clean_budgets = {pool: 0}
        for axis in sorted(selected, key=room.__getitem__):
            if room[axis] >= needed:
                continue
            additions = {}
            for clean, budget in clean_budgets.items():
                new_budget = budget + room[axis]
                if new_budget >= needed:
                    continue
                reduced = clean & ~self.over_cost[axis][0]
                if reduced == clean:
                    continue
                if reduced.bit_count() < needed - new_budget:
                    return 0
                if new_budget < min(clean_budgets.get(reduced, needed), additions.get(reduced, needed)):
                    additions[reduced] = new_budget
            clean_budgets.update(additions)
        choices = pool
        for clean, budget in sorted(clean_budgets.items(), key=lambda item: item[0].bit_count() + item[1]):
            classes = greedy_classes(clean, graph)
            count = len(classes) - (needed - budget) + 1
            if count <= 0:
                return 0
            # Omitting these classes would leave fewer than the required clean rows.
            group = sum(sorted(classes, key=int.bit_count)[:count])
            if group.bit_count() < choices.bit_count():
                choices = group
        return choices

    def search(self, pool, selected, room, needed):
        self.stats.nodes += 1
        depth = len(selected) - len(self.fixed)
        self.stats.max_depth = max(self.stats.max_depth, depth)
        if self.stats.nodes % 128 == 1:
            self.check_time()
        if needed == 0:
            self.stats.leaves += 1
            extras = tuple(self.rows[j] for j in selected[len(self.fixed):])
            return extras if fits(self.fixed, self.doubles, extras) else None
        if pool.bit_count() < needed:
            return None
        pool, attached, valid = self.matched_prefix(selected, pool)
        if not valid:
            return None
        for axis in selected:
            if room[axis] < 0:
                return None
            if room[axis] < 3:
                pool &= ~self.over_cost[axis][room[axis]]
        pool &= sum(1 << j for j in indices(pool) if room[j] >= 0)
        if pool.bit_count() < needed:
            return None
        graph = self.compatibility_graph(pool, attached & pool, selected, room)
        branch = self.branch_pool(pool, graph, selected, room, needed)
        if not branch:
            return None
        choices = sorted(indices(branch), key=lambda j: (pool & self.edges[j]).bit_count())
        self.stats.branch_nodes += 1
        self.stats.max_branch_width = max(self.stats.max_branch_width, len(choices))
        for j in choices:
            pool &= ~(1 << j)
            witness = self.search(pool & graph[j], (*selected, j), self.next_room(room, j), needed - 1)
            if witness is not None:
                return witness
        return None

    def solve(self, universe, required):
        start = process_time()
        try:
            self.prepare(universe)
        finally:
            self.stats.preparation_seconds = round(process_time() - start, 4)
        pool = (1 << len(self.candidates)) - 1
        if required is None:
            return self.search(pool, self.fixed_ids, self.initial_room, self.target)
        if required not in self.candidates:
            return None
        j = self.candidates.index(required)
        return self.search(pool & self.edges[j], (*self.fixed_ids, j),
                           self.next_room(self.initial_room, j), self.target - 1)


def run(fixed, doubles, target, seconds, required=None, universe=MASKS):
    start = process_time()
    search = SampleSearch(fixed, doubles, target, start + seconds)
    try:
        witness = search.solve(universe, required)
        search.check_time()
    except SearchLimit:
        status, witness = "timeout", None
    else:
        status = "found" if witness is not None else "exhausted"
        if witness is not None:
            assert len(witness) == target and (required is None or required in witness)
    return {
        "fixed": fixed, "doubles": doubles, "target": target, "required": required,
        "cpu_limit_seconds": seconds, "status": status, "witness": witness,
        **asdict(search.stats), "cpu_seconds": round(process_time() - start, 4),
    }


def run_case(case, seconds, required=None):
    d, rows = CASES[case]
    doubles = rows[:4] if d == 4 else rows[2:] if d == 3 else rows[:2]
    return {"case": case, **run(rows, doubles, 15 - d, seconds, required)}


def controls():
    d, fixed = CASES[0]
    doubles = fixed[:d]
    records = json.loads(Path(__file__).with_name("sample-pair-controls.json").read_bytes())
    pairwise_witness = tuple(records[0]["witness"])
    # Find a minimal planted non-face independently of the pruning formulas.
    failed = next(rows for size in range(3, len(pairwise_witness) + 1)
                  for rows in combinations(pairwise_witness, size) if not fits(fixed, doubles, rows))
    planted = failed[:-1]
    assert fits(fixed, doubles, planted)
    assert all(fits(fixed, doubles, pair) for pair in combinations(failed, 2))
    positive = run(fixed, doubles, len(planted), 2, universe=planted)
    negative = run(fixed, doubles, len(failed), 2, universe=failed)
    focused = run(fixed, doubles, len(planted), 2, required=planted[-1], universe=planted)
    truncated = run(fixed, doubles, len(planted), 0, universe=planted)
    assert positive["status"] == focused["status"] == "found"
    assert set(positive["witness"]) == set(focused["witness"]) == set(planted)
    assert negative["status"] == "exhausted" and negative["nodes"] > 0
    assert truncated["status"] == "timeout"

    comparisons = {"found": 0, "exhausted": 0}
    for (d, rows), record in zip(CASES, records, strict=True):
        copies = rows[:d] if d != 3 else rows[2:]
        pool = tuple(record["witness"][:7])
        for target in (3, 4):
            possible = any(fits(rows, copies, extra) for extra in combinations(pool, target))
            expected = "found" if possible else "exhausted"
            assert run(rows, copies, target, 2, universe=pool)["status"] == expected
            comparisons[expected] += 1
    return {"planted": planted, "pairwise_only": failed, "positive": "found",
            "required_positive": "found", "negative": "exhausted", "zero_budget": "timeout",
            "small_exhaustive_comparisons": comparisons}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group(required=True)
    mode.add_argument("--case", type=int, choices=range(len(CASES)))
    mode.add_argument("--controls", action="store_true")
    mode.add_argument("--all", action="store_true")
    parser.add_argument("--required", type=int)
    parser.add_argument("--seconds", type=float, default=27, help="Per-case preparation plus search CPU limit")
    args = parser.parse_args()
    if not 0 < args.seconds <= 60:
        parser.error("--seconds must be positive and at most 60")
    if args.required is not None and (args.case is None or args.required not in MASKS):
        parser.error("--required needs --case and a rank-four column mask")
    if args.controls:
        print(json.dumps(controls()))
    elif args.all:
        start = process_time()
        for case in range(len(CASES)):
            remaining = 479 - (process_time() - start)
            if remaining <= 0:
                print(json.dumps({"status": "aggregate_timeout", "next_case": case}), flush=True)
                break
            print(json.dumps(run_case(case, min(args.seconds, remaining))), flush=True)
    else:
        print(json.dumps(run_case(args.case, args.seconds, args.required)))
