"""Generate a full marked-layout certificate for TwentySampleColorTree.check."""

import argparse
import ctypes
from dataclasses import dataclass
from itertools import combinations
import json
from pathlib import Path
from time import process_time

from sample_color_search import CASES, MASKS
from sample_color_tree_planner import Tree, child_pool, independent_groups, numeric_check


class LimitReached(Exception):
    pass


class WitnessFound(Exception):
    pass


def load_native(path):
    library = ctypes.CDLL(str(path.resolve()))
    function = library.sample_row_test
    function.argtypes = (ctypes.POINTER(ctypes.c_ushort), ctypes.c_int)
    function.restype = ctypes.c_int

    def test(rows):
        values = (ctypes.c_ushort * len(rows))(*rows)
        return bool(function(values, len(rows)))

    return test


@dataclass
class Counts:
    nodes: int = 0
    depth: int = 0
    root_live: int = 0
    root_edges: int = 0
    root_exceptions: int = 0
    native_tests: int = 0
    reference_samples: int = 0
    checker_single_tests: int = 0
    checker_pair_tests: int = 0
    max_node_tests: int = 0


class FullPlanner:
    def __init__(self, oracle, deadline, max_nodes):
        self.oracle = oracle
        self.deadline = deadline
        self.max_nodes = max_nodes
        self.counts = Counts()

    def check_time(self):
        if process_time() >= self.deadline:
            raise LimitReached

    def test(self, rows):
        self.counts.native_tests += 1
        if self.counts.native_tests % 512 == 1:
            self.check_time()
        ok = self.oracle(rows)
        if self.counts.native_tests % 257 == 1:
            assert ok == numeric_check(rows)
            self.counts.reference_samples += 1
        return ok

    def visit(self, need, base, pool, allowed=None, earlier=None, depth=0):
        self.check_time()
        if self.counts.nodes >= self.max_nodes:
            raise LimitReached
        self.counts.nodes += 1
        self.counts.depth = max(self.counts.depth, depth)
        if need == 0:
            assert numeric_check(base)
            raise WitnessFound(base)
        if allowed is None:
            live = tuple(row for row in pool if self.test((row, *base)))
            self.counts.root_live = len(live)
        else:
            # Parent edges already evaluated these exact singleton extensions of this child.
            live = tuple(row for row in pool if row in allowed)
        if len(live) < need:
            self.record_node(pool, [])
            return Tree([[row] for row in live], [])
        graph = [0] * len(live)
        neighbors = {row: set() for row in live}
        for i, j in combinations(range(len(live)), 2):
            a, b = live[i], live[j]
            if earlier is not None and b not in earlier[a]:
                continue
            if self.test((a, b, *base)):
                graph[i] |= 1 << j
                graph[j] |= 1 << i
                neighbors[a].add(b)
                neighbors[b].add(a)
        if depth == 0:
            self.counts.root_edges = sum(row.bit_count() for row in graph) // 2
        groups = min((independent_groups(live, graph, mode) for mode in range(3)),
                     key=lambda g: (-sum(map(len, g[:need - 1])), len(g), g))
        colors = groups[:need - 1]
        roots = {row for group in groups[need - 1:] for row in group}
        if depth == 0:
            self.counts.root_exceptions = len(roots)
        self.record_node(pool, colors)
        children = [
            (row, self.visit(need - 1, (row, *base), child_pool(live, roots, row),
                             neighbors[row], neighbors, depth + 1))
            for row in sorted(roots)
        ]
        return Tree(colors, children)

    def record_node(self, pool, colors):
        single = len(pool)
        pairs = sum(len(color) * (len(color) - 1) for color in colors)
        self.counts.checker_single_tests += single
        self.counts.checker_pair_tests += pairs
        self.counts.max_node_tests = max(self.counts.max_node_tests, single + pairs)


def tree_json(tree):
    return [tree.colors, [[row, tree_json(child)] for row, child in tree.children]]


def tree_from_json(raw):
    colors, children = raw
    return Tree(colors, [(row, tree_from_json(child)) for row, child in children])


def write_lean(case, certificate, tree, path):
    limits = "set_option maxRecDepth 20000 in\nset_option maxHeartbeats 2000000 in\n"
    definitions = []

    def size(node):
        return 1 + sum(size(child) for _, child in node.children)

    def expression(node, indent=0):
        space = " " * indent
        if not node.children:
            return f".node {node.colors} []"
        entries = []
        nested_nodes = size(node)
        for row, child in node.children:
            if nested_nodes > 60:
                children = expression(child, 2)
                name = f"part{len(definitions)}"
                definitions.append(f"{limits}private def {name} : Tree :=\n  {children}\n")
            else:
                name = expression(child, indent + 2)
            entries.append(f"{space}  ({row}, {name})")
        return f".node {node.colors} [\n" + ",\n".join(entries) + f"\n{space}]"

    root = expression(tree, 2)
    namespace = f"CoverForty.TwentySample.ColorTree.FullCase{case}"
    text = (
        f"import TwentySampleColorTree\n\nnamespace {namespace}\n\n"
        f"-- Full fixed-layout pool. Generated by checkpoint4/full_color_tree_planner.py.\n"
        f"def need : Nat := {certificate['need']}\n"
        f"def base : List Nat := {certificate['base']}\n"
        f"def pool : List Nat := {certificate['pool']}\n\n"
        + "\n".join(definitions) + f"\n{limits}def tree : Tree :=\n  {root}\n\nend {namespace}\n"
    )
    path.write_text(text, encoding="utf-8")
    return len(definitions)


def run(case, test, seconds, max_nodes, json_path, lean_path):
    d, fixed = CASES[case]
    doubles = fixed[2:] if d == 3 else fixed[:d]
    base = (*fixed, *doubles)
    pool = tuple(row for row in MASKS if row not in fixed and all(row & anchor for anchor in fixed))
    need = 15 - d
    start = process_time()
    planner = FullPlanner(test, start + seconds, max_nodes)
    result = {"case": case, "need": need, "pool": len(pool), "cpu_limit": seconds}
    try:
        tree = planner.visit(need, base, pool)
    except LimitReached:
        result["status"] = "cutoff"
    except WitnessFound as found:
        result.update(status="witness", witness=found.args[0])
    else:
        result["status"] = "complete"
        certificate = {"case": case, "need": need, "base": list(base), "pool": list(pool)}
        if json_path is not None:
            json_path.write_text(json.dumps({**certificate, "tree": tree_json(tree)}, separators=(",", ":")) + "\n",
                                 encoding="utf-8")
            result["json_bytes"] = json_path.stat().st_size
        if lean_path is not None:
            result["lean_private_defs"] = write_lean(case, certificate, tree, lean_path)
            result["lean_bytes"] = lean_path.stat().st_size
    return {**result, **vars(planner.counts), "cpu_seconds": round(process_time() - start, 4)}


def verify_python(path, seconds):
    """Replay stored data against the separate Python mirror with no planning heuristics."""
    data = json.loads(path.read_text(encoding="utf-8"))
    start = process_time()
    count = 0

    def test(rows):
        nonlocal count
        count += 1
        if count % 512 == 1 and process_time() - start >= seconds:
            raise LimitReached
        return numeric_check(rows)

    # Imported lazily so the planner cannot accidentally use its verifier for pruning.
    from sample_color_tree_planner import check
    try:
        accepted = check(test, data["need"], tuple(data["base"]), tuple(data["pool"]),
                         tree_from_json(data["tree"]))
    except LimitReached:
        status = "cutoff"
    else:
        status = "accepted" if accepted else "rejected"
    return {"status": status, "case": data["case"], "tests": count,
            "cpu_seconds": round(process_time() - start, 4)}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group(required=True)
    mode.add_argument("--case", type=int, choices=range(len(CASES)))
    mode.add_argument("--verify-python", type=Path)
    parser.add_argument("--native", type=Path)
    parser.add_argument("--seconds", type=float, default=90)
    parser.add_argument("--max-nodes", type=int, default=70000)
    parser.add_argument("--json", type=Path)
    parser.add_argument("--lean", type=Path)
    args = parser.parse_args()
    if not 0 < args.seconds <= 180 or args.max_nodes < 1:
        parser.error("use a positive CPU bound no greater than 180 seconds and a positive node bound")
    if args.verify_python:
        result = verify_python(args.verify_python, args.seconds)
    else:
        test = load_native(args.native) if args.native else numeric_check
        result = run(args.case, test, args.seconds, args.max_nodes, args.json, args.lean)
    print(json.dumps(result))
