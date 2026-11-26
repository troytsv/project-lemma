"""Plan a conventional certificate for TwentySampleColorTree.check."""

import argparse
from dataclasses import dataclass
from functools import lru_cache
from itertools import combinations, permutations, product
import json
from pathlib import Path
import re
from time import process_time

from check_sample_pair_controls import fits
from sample_color_search import CASES, MASKS, indices


ROOTS = (54, 928, 1920, 2092, 2352, 6273)


@dataclass
class Tree:
    colors: list
    children: list


class PlannerLimit(Exception):
    pass


class WitnessFound(Exception):
    pass


def child_pool(live, roots, selected):
    return tuple(row for row in live if row not in roots or selected < row)


def fixed_orbit(mask, fixed):
    """Column permutations preserving the four doubled types and singleton."""
    cells = [[] for _ in range(32)]
    for col in range(15):
        signature = sum(1 << j for j, row in enumerate(fixed) if row & (1 << col))
        cells[signature].append(col)
    sizes = tuple(map(len, cells))
    selected = tuple(sum(bool(mask & (1 << col)) for col in cell) for cell in cells)
    orbit = set()
    for perm in permutations(range(4)):
        target = tuple((s & 16) | sum(1 << perm[j] for j in range(4) if s & (1 << j))
                       for s in range(32))
        if any(sizes[s] != sizes[t] for s, t in enumerate(target)):
            continue
        choices = [list(combinations(cells[t], selected[s])) for s, t in enumerate(target)
                   if selected[s]]
        orbit.update(sum(1 << col for cell in pattern for col in cell) for pattern in product(*choices))
    return tuple(sorted(orbit))


def check(test, need, base, pool, tree):
    """Structural mirror of the Lean checker, independent of graph heuristics."""
    if need == 0:
        return False
    live = tuple(row for row in pool if test((row, *base)))
    roots = {row for row, _ in tree.children}
    covered = roots | {row for color in tree.colors for row in color}
    return (
        len(tree.colors) < need
        and all(row in covered for row in live)
        and all(not test((a, b, *base)) for c in tree.colors for a in c for b in c if a != b)
        and all(check(test, need - 1, (row, *base), child_pool(live, roots, row), child)
                for row, child in tree.children)
    )


def independent_groups(live, graph, mode):
    """Build an independent partition, preferring large groups."""
    pool = (1 << len(live)) - 1
    groups = []
    while pool:
        remaining = pool
        color = []
        while remaining:
            if mode == 0:
                j = min(indices(remaining), key=lambda i: (remaining & graph[i]).bit_count())
            elif mode == 1:
                j = min(indices(remaining), key=lambda i: (pool & graph[i]).bit_count())
            else:
                j = remaining.bit_length() - 1
            color.append(live[j])
            pool ^= 1 << j
            remaining &= pool & ~graph[j]
        groups.append(color)
    return sorted(groups, key=lambda group: (-len(group), group))


class Planner:
    def __init__(self, test, deadline, max_nodes):
        self.test = lru_cache(maxsize=150000)(test)
        self.deadline = deadline
        self.max_nodes = max_nodes
        self.nodes = 0
        self.root_live = 0
        self.root_exceptions = 0
        self.max_depth = 0

    def visit(self, need, base, pool, depth=0):
        if self.nodes >= self.max_nodes or process_time() >= self.deadline:
            raise PlannerLimit
        self.nodes += 1
        self.max_depth = max(self.max_depth, depth)
        if need == 0:
            raise WitnessFound(base)
        live = tuple(row for row in pool if self.test((row, *base)))
        if depth == 0:
            self.root_live = len(live)
        if len(live) < need:
            return Tree([[row] for row in live], [])
        graph = [0] * len(live)
        for i, j in combinations(range(len(live)), 2):
            if self.test((live[i], live[j], *base)):
                graph[i] |= 1 << j
                graph[j] |= 1 << i
        # Keep the largest need-1 color classes, then branch on every uncovered live row.
        useful = min((independent_groups(live, graph, mode) for mode in range(3)),
                     key=lambda g: (-sum(map(len, g[:need - 1])), len(g), g))
        colors = useful[:need - 1]
        roots = {row for group in useful[need - 1:] for row in group}
        if depth == 0:
            self.root_exceptions = len(roots)
        children = [(row, self.visit(need - 1, (row, *base), child_pool(live, roots, row), depth + 1))
                    for row in sorted(roots)]
        return Tree(colors, children)


def numeric_test(fixed, doubles):
    copies = tuple(fixed) + tuple(doubles)

    def test(rows):
        # Every generated context is a list of distinct extras followed by the physical fixed copies.
        if rows[-len(copies):] != copies:
            raise ValueError("invalid numeric fixed suffix")
        return fits(fixed, doubles, rows[:-len(copies)])

    return test


def numeric_check(rows):
    """Evaluate the Lean numeric conditions directly on physical copies."""
    for a in rows:
        if any(not (a & b) for b in rows):
            return False
        if sum(max(0, (a & b).bit_count() - 1) for b in rows) > 8:
            return False
    loads = tuple(sum(bool(row & (1 << col)) for row in rows) for col in range(15))
    if max(loads) > 12:
        return False
    types = tuple(dict.fromkeys(rows))
    for a in types:
        partners = [b for b in types if (a & b).bit_count() == 3]
        if len(partners) > 1:
            return False
        if partners:
            b = partners[0]
            common = a & b
            left, right = a ^ common, b ^ common
            twice = 2 * sum(row & common == common for row in rows)
            if (max(loads[left.bit_length() - 1], loads[right.bit_length() - 1]) + twice > 8
                    or any(row & left and row & right for row in rows)):
                return False
    return True


def render(tree, indent=0):
    prefix = " " * indent
    colors = "[" + ", ".join(str(color) for color in tree.colors) + "]"
    if not tree.children:
        return f".node {colors} []"
    children = ",\n".join(f"{prefix}  ({row}, {render(child, indent + 2)})"
                          for row, child in tree.children)
    return f".node {colors} [\n{children}\n{prefix}]"


def declarations(suffix, tree):
    def nodes(node):
        return 1 + sum(nodes(child) for _, child in node.children)

    name = f"tree{suffix}"
    if nodes(tree) <= 100:
        return f"def {name} : Tree :=\n  {render(tree, 2)}\n"
    limits = "set_option maxRecDepth 20000 in\nset_option maxHeartbeats 2000000 in\n"
    parts = [
        f"{limits}private def {name}Child{row} : Tree :=\n  {render(child, 2)}\n"
        for row, child in tree.children
    ]
    roots = ",\n".join(f"    ({row}, {name}Child{row})" for row, _ in tree.children)
    parts.append(f"{limits}def {name} : Tree :=\n  .node {tree.colors} [\n{roots}\n  ]\n")
    return "\n".join(parts)


def repack_lean(path):
    """Split an earlier emitted literal without rerunning the search."""
    source = path.read_text(encoding="utf-8")
    header = re.search(r"^def tree(\d+) : Tree :=\n", source, flags=re.MULTILINE)
    if header is None or "private def tree" in source:
        raise ValueError("expected an earlier unsplit tree literal")
    end = source.index("\nend ", header.end())
    tokens = iter(re.findall(r"\.node|\d+|[][(),]", source[header.end():end]))
    current = next(tokens, None)

    def take(token=None):
        nonlocal current
        value = current
        if token is not None and token != value:
            raise ValueError(f"expected {token!r}, found {value!r}")
        current = next(tokens, None)
        return value

    def items(parse):
        take("[")
        result = []
        while current != "]":
            result.append(parse())
            if current == "]":
                break
            take(",")
        take("]")
        return result

    def child():
        take("(")
        row = int(take())
        take(",")
        node = tree()
        take(")")
        return row, node

    def tree():
        take(".node")
        return Tree(items(lambda: items(lambda: int(take()))), items(child))

    node = tree()
    if current is not None:
        raise ValueError("unexpected trailing tree tokens")
    path.write_text(source[:header.start()] + declarations(header[1], node) + source[end:],
                    encoding="utf-8")
    return {"repacked": str(path), "root_exceptions": len(node.children), "lean_bytes": path.stat().st_size}


def write_lean(destination, required, need, base, pool, tree, low, high, excluded):
    scope = f"rank-four masks meeting the fixed types in [{low}, {high}], excluding {list(excluded)}"
    namespace = "CoverForty.TwentySample.ColorTree.Pilot" + (".Restricted" if excluded else "")
    suffix = str(required)
    source = (
        "import TwentySampleColorTree\n\n"
        f"namespace {namespace}\n\n"
        f"-- Generated by checkpoint4/sample_color_tree_planner.py for {scope}.\n"
        f"def need{suffix} : Nat := {need}\n"
        f"def base{suffix} : List Nat := {list(base)}\n"
        f"def pool{suffix} : List Nat := {list(pool)}\n\n"
        f"{declarations(suffix, tree)}\n"
        f"end {namespace}\n"
    )
    destination.write_text(source, encoding="utf-8")
    return destination.stat().st_size


def controls():
    test = lambda rows: len(rows) == len(set(rows)) and not ({2, 3} <= set(rows))
    pool = (1, 2, 3)
    need = 3
    brute = [rows for rows in combinations(pool, need) if test(rows)]
    assert brute == []
    planner = Planner(test, process_time() + 2, 100)
    tree = planner.visit(need, (), pool)
    assert check(test, need, (), pool, tree)
    assert not check(test, need, (), pool, Tree([[1, 2, 3]], []))
    assert not check(test, need, (), pool, Tree([[1], [2, 3]], [(1, Tree([], []))]))
    assert child_pool((1, 2, 3, 4), {1, 3}, 3) == (2, 4)
    viable = [rows for rows in combinations(pool, 2) if test(rows)]
    assert viable
    try:
        Planner(test, process_time() + 2, 100).visit(2, (), pool)
    except WitnessFound as found:
        assert tuple(sorted(found.args[0])) in viable
    else:
        raise AssertionError("planner missed a planted solution")
    numeric_examples = (
        ((15, 15, 113, 113), True), ((15, 15, 15, 113, 113), False),
        ((15, 240), False), ((15, 15, 23), True),
        ((15, 23, 39), False), ((15, 23, 57), False), ((15, 15, 23, 23), False),
    )
    assert all(numeric_check(rows) == expected for rows, expected in numeric_examples)
    return {"exhaustion": "passed", "planted_witness": "passed",
            "invalid_tree_controls": 2, "child_pool": "passed", "numeric_controls": len(numeric_examples)}


def run(required, seconds, max_nodes, low, high, destination, excluded_roots=()):
    _, fixed = CASES[0]
    doubles = fixed[:4]
    base = (required, *fixed, *doubles)
    excluded = tuple(sorted({row for root in excluded_roots for row in fixed_orbit(root, fixed)}))
    if required in excluded:
        raise ValueError("required mask belongs to an excluded orbit")
    test = numeric_test(fixed, doubles)
    if not test(base):
        raise ValueError("required mask does not pass the initial numeric test")
    pool = tuple(row for row in MASKS if low <= row <= high and row not in base and row not in excluded
                 and all(row & fixed_row for fixed_row in fixed))
    need = 10
    start = process_time()
    planner = Planner(test, start + seconds, max_nodes)
    result = {"required": required, "need": need, "pool": len(pool), "range": [low, high]}
    if excluded:
        result["excluded_masks"] = excluded
    try:
        tree = planner.visit(need, base, pool)
    except PlannerLimit:
        result["status"] = "cutoff"
    except WitnessFound as found:
        assert test(found.args[0]) and numeric_check(found.args[0])
        result.update(status="witness", witness=found.args[0])
    else:
        assert check(numeric_check, need, base, pool, tree)
        result.update(status="checked_by_python", lean_bytes=0)
        if destination is not None:
            result["lean_bytes"] = write_lean(destination, required, need, base, pool, tree,
                                              low, high, excluded)
    return {**result, "nodes": planner.nodes, "root_live": planner.root_live,
            "root_exceptions": planner.root_exceptions, "max_depth": planner.max_depth,
            "cpu_seconds": round(process_time() - start, 4)}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group(required=True)
    mode.add_argument("--controls", action="store_true")
    mode.add_argument("--required", type=int, choices=ROOTS)
    mode.add_argument("--repack", type=Path)
    parser.add_argument("--seconds", type=float, default=15)
    parser.add_argument("--max-nodes", type=int, default=1000)
    parser.add_argument("--low", type=int, default=0)
    parser.add_argument("--high", type=int, default=32767)
    parser.add_argument("--lean", type=Path)
    parser.add_argument("--exclude-orbit", type=int, choices=ROOTS, action="append", default=[])
    args = parser.parse_args()
    if not 0 < args.seconds <= 30 or not 0 < args.max_nodes <= 5000 or not 0 <= args.low <= args.high < 32768:
        parser.error("use a positive limit up to 30 CPU seconds, up to 5000 nodes, and a valid mask interval")
    if args.controls:
        result = controls()
    elif args.repack is not None:
        result = repack_lean(args.repack)
    else:
        result = run(args.required, args.seconds, args.max_nodes, args.low, args.high, args.lean, args.exclude_orbit)
    print(json.dumps(result))
