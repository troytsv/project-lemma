"""Generate and independently replay rejection tapes for TwentySampleHintTree."""

import argparse
import ast
from collections import Counter
import ctypes
from dataclasses import dataclass
from itertools import combinations
import json
from pathlib import Path
import re
from time import process_time

from full_color_tree_planner import tree_from_json
from sample_color_search import CASES, MASKS
from sample_color_tree_planner import Planner, Tree


class Deadline(Exception):
    pass


@dataclass
class Hints:
    tape: int
    children: list


def queries(base, pool, colors, roots):
    seen = {x for group in colors for x in group} | set(roots)
    yield from ((x, *base) for x in pool if x not in seen)
    for group in colors:
        yield from ((x, y, *base) for x, y in combinations(group, 2) if x != y)


def choose_hint(rows):
    for i, r in enumerate(rows):
        if any(r & s == 0 for s in rows):
            return 4 * i
    for i, r in enumerate(rows):
        if sum((r & s).bit_count() - 1 for s in rows) > 8:
            return 4 * i + 1
    loads = [sum(bool(r & (1 << col)) for r in rows) for col in range(15)]
    for i, value in enumerate(loads):
        if value > 12:
            return 4 * i + 2
    types = tuple(dict.fromkeys(rows))
    for i, r in enumerate(rows):
        partners = [s for s in types if (r & s).bit_count() == 3]
        if len(partners) > 1:
            return 4 * i + 3
        if not partners:
            continue
        s = partners[0]
        if r.bit_count() != 4 or s.bit_count() != 4:
            continue
        common = r & s
        a, b = r ^ common, s ^ common
        pivots = sum(t & common == common for t in rows)
        if (max(loads[a.bit_length() - 1], loads[b.bit_length() - 1]) + 2 * pivots > 8
                or any(t & a and t & b for t in rows)):
            return 4 * i + 3
    raise ValueError(f"query passed rowTest: {rows}")


def reject_at(rows, byte):
    """Replay a single byte against the mathematical predicate in rejectAt."""
    i, tag = divmod(byte, 4)
    if tag == 2:
        return 0 <= i < 15 and sum((s >> i) & 1 for s in rows) > 12
    if not 0 <= i < len(rows):
        return False
    row = rows[i]
    if tag == 0:
        return not all(row & s for s in rows)
    if tag == 1:
        return sum(max(0, (row & s).bit_count() - 1) for s in rows) > 8
    partners = {s for s in rows if (row & s).bit_count() == 3}
    if len(partners) != 1:
        return len(partners) > 1
    other, = partners
    if row.bit_count() != 4 or other.bit_count() != 4:
        return False
    p, q = row & ~other, other & ~row
    shared = row & other
    common_charge = 2 * sum((r & shared) == shared for r in rows)
    return (any(sum(bool(r & c) for r in rows) + common_charge > 8 for c in (p, q))
            or any(r & (p | q) == p | q for r in rows))


def declared_context(tree):
    roots = tuple(row for row, _ in tree.children)
    live = tuple(row for group in tree.colors for row in group) + roots
    return roots, live


def generate(tree, base, pool, choose, counts, check_time):
    check_time()
    roots, live = declared_context(tree)
    root_set = set(roots)
    values = bytearray()
    for rows in queries(base, pool, tree.colors, roots):
        hint = choose(rows)
        values.append(hint)
        counts[hint % 4] += 1
    return Hints(int.from_bytes(values, "little"), [
        generate(child, (root, *base), tuple(y for y in live if y not in root_set or root < y),
                 choose, counts, check_time)
        for root, child in tree.children
    ])


def replay(tree, hints, need, base, pool, stats, check_time):
    check_time()
    if need < 1 or len(tree.colors) >= need or len(tree.children) != len(hints.children):
        raise ValueError("invalid tree/tape shape")
    roots, live = declared_context(tree)
    tape = hints.tape
    used = 0

    def consume(rows):
        nonlocal tape, used
        hint = tape & 255
        tape >>= 8
        used += 1
        if not reject_at(rows, hint):
            raise ValueError(f"byte {used - 1} rejected {rows} without a valid hint ({hint})")

    members = set(live)
    for x in pool:
        if x not in members:
            consume((x, *base))
    for group in tree.colors:
        for i, x in enumerate(group):
            for y in group[i + 1:]:
                if x != y:
                    consume((x, y, *base))
    if tape:
        raise ValueError("nonzero bytes after end of tape")
    stats["nodes"] += 1
    stats["bytes"] += used
    stats["max_node_bytes"] = max(stats["max_node_bytes"], used)
    stats["nonzero_storage_bytes"] += (hints.tape.bit_length() + 7) // 8
    for (root, child), child_hints in zip(tree.children, hints.children, strict=True):
        child_pool = tuple(x for x in live if x > root or x not in roots)
        replay(child, child_hints, need - 1, (root, *base), child_pool, stats, check_time)


def rebuild54():
    _, fixed = CASES[0]
    base = (54, *fixed, *fixed[:4])
    pool = tuple(r for r in MASKS if r not in base and all(r & a for a in fixed))
    from sample_color_tree_planner import numeric_test
    test = numeric_test(fixed, fixed[:4])
    tree = Planner(test, process_time() + 10, 1000).visit(10, base, pool)
    return tree, 10, base, pool


def read_lean_pilot(path):
    """Read generated Pilot literals, including split root-child definitions."""
    source = path.read_text(encoding="utf-8")
    suffix = re.search(r"^def need(\d+) : Nat := (\d+)$", source, re.MULTILINE)
    if suffix is None:
        raise ValueError("expected a numeric generated Pilot module")
    root, need = suffix[1], int(suffix[2])
    known = {}
    definitions = re.finditer(
        r"^(?:private )?def (tree\w*) : Tree :=\n(.*?)(?=^(?:set_option|private def|def|end)\s|\Z)",
        source, re.MULTILINE | re.DOTALL,
    )
    for definition in definitions:
        tokens = iter(re.findall(r"\.node|tree\w+|\d+|[][(),]", definition[2]))
        current = next(tokens, None)

        def take(expected=None):
            nonlocal current
            value = current
            if expected is not None and value != expected:
                raise ValueError(f"expected {expected}, got {value}")
            current = next(tokens, None)
            return value

        def read_list(read_item):
            take("[")
            result = []
            while current != "]":
                result.append(read_item())
                if current == "]":
                    break
                take(",")
            take("]")
            return result

        def read_child():
            take("(")
            row = int(take())
            take(",")
            child = read_tree()
            take(")")
            return row, child

        def read_tree():
            if current != ".node":
                return known[take()]
            take(".node")
            return Tree(read_list(lambda: read_list(lambda: int(take()))), read_list(read_child))

        known[definition[1]] = read_tree()
        if current is not None:
            raise ValueError("trailing tokens in generated tree")

    def read_rows(prefix):
        match = re.search(rf"^def {prefix}{root} : List Nat := (\[.*\])$", source, re.MULTILINE)
        if match is None:
            raise ValueError(f"missing {prefix} list")
        return tuple(ast.literal_eval(match[1]))

    namespace = "Pilot.Restricted" if "namespace CoverForty.TwentySample.ColorTree.Pilot.Restricted" in source else "Pilot"
    return known[f"tree{root}"], need, read_rows("base"), read_rows("pool"), namespace, f"hints{root}"


def write_lean(destination, namespace, name, hints):
    options = "set_option maxRecDepth 20000 in\nset_option maxHeartbeats 2000000 in\n"
    parts = []

    def size(node):
        return 1 + sum(size(child) for child in node.children)

    def emit(node, indent):
        tape = hex(node.tape)
        if not node.children:
            return f".node {tape} []"
        split = size(node) > 60
        elements = []
        for child in node.children:
            if split:
                child_term = emit(child, 2)
                child_name = f"{name}Part{len(parts)}"
                parts.append(f"{options}private def {child_name} : Hints :=\n  {child_term}\n")
                elements.append(child_name)
            else:
                elements.append(emit(child, indent + 2))
        space = " " * indent
        return f".node {tape} [\n" + ",\n".join(space + "  " + term for term in elements) + f"\n{space}]"

    root = emit(hints, 2)
    text = (
        f"import TwentySampleHintTree\n\nnamespace CoverForty.TwentySample.ColorTree.{namespace}\n\n"
        + "\n".join(parts)
        + f"\n{options}def {name} : Hints :=\n  {root}\n\n"
        f"end CoverForty.TwentySample.ColorTree.{namespace}\n"
    )
    destination.write_text(text, encoding="utf-8")
    return destination.stat().st_size


def load_native(path):
    library = ctypes.CDLL(str(path.resolve()))
    function = library.sample_reject_hint
    function.argtypes = (ctypes.POINTER(ctypes.c_ushort), ctypes.c_int)
    function.restype = ctypes.c_int

    def choose(rows):
        values = (ctypes.c_ushort * len(rows))(*rows)
        byte = function(values, len(rows))
        if not 0 <= byte < 256:
            raise ValueError(f"query passed or was outside the numeric domain: {rows}")
        return byte

    return choose


def controls():
    assert list(queries((), (1, 2, 3, 4, 5), [[3, 2, 2, 1]], (5,))) == [
        (4,), (3, 2), (3, 2), (3, 1), (2, 1), (2, 1),
    ]
    for rows, byte in (((15, 240), 0), ((15, 15, 15, 113, 113), 1),
                       ((15, 23, 39), 3), ((15,) * 13, 2)):
        assert reject_at(rows, byte)
        assert reject_at(rows, choose_hint(rows))
    assert not reject_at((15, 113), 250)
    assert not reject_at((15, 113), 0)
    assert [((int.from_bytes(b"\x01\x02", "little") >> (8 * i)) & 255) for i in range(2)] == [1, 2]
    return {"query_order": "passed", "all_tags": "passed", "bad_hints": "passed", "byte_order": "passed"}


def run(tree, need, base, pool, chooser, seconds, namespace, name, destination):
    start = process_time()

    def check_time():
        if process_time() - start >= seconds:
            raise Deadline

    counts = Counter()
    stats = Counter()
    try:
        hints = generate(tree, base, pool, chooser, counts, check_time)
        generated = process_time() - start
        replay(tree, hints, need, base, pool, stats, check_time)
    except Deadline:
        status = "cutoff"
    else:
        status = "verified_python"
    result = {"status": status, "need": need, "pool": len(pool), "tag_counts": dict(sorted(counts.items())),
              "replay": stats, "cpu_seconds": round(process_time() - start, 4)}
    if status == "verified_python":
        assert stats["bytes"] == sum(counts.values())
        result["generation_cpu_seconds"] = round(generated, 4)
        if destination:
            result["lean_bytes"] = write_lean(destination, namespace, name, hints)
    return result


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group(required=True)
    mode.add_argument("--controls", action="store_true")
    mode.add_argument("--pilot54", action="store_true")
    mode.add_argument("--tree-json", type=Path)
    mode.add_argument("--tree-lean", type=Path)
    parser.add_argument("--lean", type=Path)
    parser.add_argument("--seconds", type=float, default=150)
    parser.add_argument("--native", type=Path)
    args = parser.parse_args()
    if not 0 < args.seconds <= 180:
        parser.error("--seconds must be positive and no greater than 180")
    if args.controls:
        print(json.dumps(controls()))
    else:
        if args.pilot54:
            tree, need, base, pool = rebuild54()
            namespace, name = "Pilot", "hints54"
        elif args.tree_lean:
            tree, need, base, pool, namespace, name = read_lean_pilot(args.tree_lean)
        else:
            data = json.loads(args.tree_json.read_text(encoding="utf-8"))
            tree, need = tree_from_json(data["tree"]), data["need"]
            base, pool = tuple(data["base"]), tuple(data["pool"])
            namespace, name = f"FullCase{data['case']}", "hints"
        chooser = load_native(args.native) if args.native else choose_hint
        print(json.dumps(run(tree, need, base, pool, chooser, args.seconds, namespace, name, args.lean)))
