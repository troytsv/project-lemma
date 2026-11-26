"""Generate the bounded root 54 conflict-cache pilot and compare numeric replay."""

import argparse
from collections import Counter, defaultdict
from dataclasses import dataclass
from itertools import combinations
import json
from pathlib import Path
import re
from time import process_time

from sample_color_tree_planner import Tree, numeric_check, render
from sample_hint_tapes import Hints, choose_hint, declared_context, queries, read_lean_pilot, reject_at, replay


BASE = (54, 212, 263, 537, 1121, 170, 212, 263, 537, 1121)
WIDTH = 24
NAMESPACE = "CoverForty.TwentySample.ConflictCache.Pilot54"


@dataclass(frozen=True)
class Entry:
    addresses: tuple
    mask: int
    hint: int


def translated(tree, address):
    return Tree([[address[row] for row in group] for group in tree.colors],
                [(address[row], translated(child, address)) for row, child in tree.children])


def address_mask(rows):
    mask = 0
    for row in rows:
        mask |= 1 << row
    return mask


class ConflictTable:
    def __init__(self, codebook):
        self.codebook = codebook
        self.entries = []
        self.by_size = defaultdict(dict)
        self.reused = 0
        self.cover_sizes = Counter()

    def decode(self, addresses):
        return tuple(self.codebook[i] for i in addresses) + BASE

    def key(self, rows):
        selected = tuple(sorted(rows))
        if len(set(selected)) != len(selected):
            raise ValueError("repeated address in a query")
        for size in sorted(self.by_size):
            for subset in combinations(selected, size):
                if subset in self.by_size[size]:
                    self.reused += 1
                    self.cover_sizes[size] += 1
                    return self.by_size[size][subset]
        if numeric_check(self.decode(selected)):
            raise ValueError(f"passing row test for {selected}")
        minimal = selected
        for address in selected:
            smaller = tuple(k for k in minimal if k != address)
            if not numeric_check(self.decode(smaller)):
                minimal = smaller
        witness = choose_hint(self.decode(minimal))
        key = len(self.entries)
        if key >= 1 << WIDTH:
            raise ValueError("table index exceeds tape width")
        self.entries.append(Entry(minimal, address_mask(minimal), witness))
        self.by_size[len(minimal)][minimal] = key
        self.cover_sizes[len(minimal)] += 1
        return key

    def certify(self):
        for row in self.entries:
            addresses = row.addresses
            assert addresses and all(0 <= i < len(self.codebook) for i in addresses)
            assert len(addresses) == len(set(addresses)) and addresses == tuple(sorted(addresses))
            assert row.mask == sum(1 << i for i in addresses)
            assert reject_at(self.decode(addresses), row.hint)

    def certify_minimal(self):
        for row in self.entries:
            addresses = row.addresses
            assert all(numeric_check(self.decode(rest))
                       for rest in combinations(addresses, len(addresses) - 1))


def generate(table, tree, base, pool):
    roots, live = declared_context(tree)
    tape = bytearray()
    for rows in queries(base, pool, tree.colors, roots):
        tape.extend(table.key(rows).to_bytes(WIDTH // 8, "little"))
    return Hints(int.from_bytes(tape, "little"), [
        generate(table, child, (root, *base), tuple(y for y in live if y not in roots or root < y))
        for root, child in tree.children
    ])


def replay_cache(entries, tree, hints, need, base, pool):
    if need < 1 or len(tree.colors) >= need or len(tree.children) != len(hints.children):
        raise ValueError("invalid cache certificate shape")
    roots = [root for root, _ in tree.children]
    live = [x for group in tree.colors for x in group] + roots
    live_set = set(live)
    tape = hints.tape
    tests = 0

    def check(rows):
        nonlocal tape, tests
        key = tape & ((1 << WIDTH) - 1)
        tape >>= WIDTH
        tests += 1
        assert key < len(entries)
        query_mask = address_mask(rows)
        assert entries[key].mask & query_mask == entries[key].mask

    for x in pool:
        if x not in live_set:
            check((x, *base))
    for group in tree.colors:
        for i, x in enumerate(group):
            for y in group[i + 1:]:
                if x != y:
                    check((x, y, *base))
    assert tape == 0
    for (x, child), tape_child in zip(tree.children, hints.children, strict=True):
        tests += replay_cache(entries, child, tape_child, need - 1, (x, *base),
                              tuple(y for y in live if y > x or y not in roots))
    return tests


def read_numeric_hints(path):
    source = path.read_text(encoding="utf-8").split("def hints54 : Hints :=", maxsplit=1)[1]
    tokens = iter(re.findall(r"\.node|0x[0-9a-f]+|[][\x2c]", source))

    def body():
        tape = int(next(tokens), 16)
        assert next(tokens) == "["
        children = []
        separator = next(tokens)
        while separator != "]":
            assert separator == ".node"
            children.append(body())
            separator = next(tokens)
            if separator == ",":
                separator = next(tokens)
        return Hints(tape, children)

    assert next(tokens) == ".node"
    result = body()
    assert next(tokens, None) is None
    return result


def packed_bytes(hints):
    return (hints.tape.bit_length() + 7) // 8 + sum(map(packed_bytes, hints.children))


def render_hints(hints, level=0):
    if not hints.children:
        return f".node {hex(hints.tape)} []"
    indent = " " * level
    children = ",\n".join(indent + "  " + render_hints(c, level + 2) for c in hints.children)
    return f".node {hex(hints.tape)} [\n{children}\n{indent}]"


def write_lean(path, codebook, need, tree, entries, hints):
    limits = "set_option maxRecDepth 20000 in\nset_option maxHeartbeats 2000000 in\n"
    tables = []
    parts = []
    for j in range(0, len(entries), 64):
        name = f"cells{j // 64}"
        data = ",\n  ".join(f"⟨{list(e.addresses)}, {hex(e.mask)}, {e.hint}⟩"
                            for e in entries[j:j + 64])
        tables.append(f"{limits}private def {name} : Array Cell := #[\n  {data}\n]\n")
        parts.append(name)
    source = (
        f"import TwentySampleConflictCache\nimport TwentySampleHintTree\n\n"
        f"namespace {NAMESPACE}\nopen CoverForty.TwentySample.ColorTree\n\n"
        f"def A : Array Nat := #{list(codebook)}\n"
        f"def base : List Nat := {list(BASE)}\n"
        f"def pool : List Nat := List.range {len(codebook)}\n"
        f"def need : Nat := {need}\n\n"
        f"{limits}def tree : Tree :=\n  {render(tree, 2)}\n\n"
        + "\n".join(tables) + f"\ndef table : Array Cell := {' ++ '.join(parts)}\n\n"
        + f"{limits}def hints : Hints :=\n  {render_hints(hints, 2)}\n\n"
        f"end {NAMESPACE}\n"
    )
    path.write_text(source, encoding="utf-8", newline="\n")
    return path.stat().st_size


def benchmark(fn, repeats):
    start = process_time()
    for _ in range(repeats):
        fn()
    return round(process_time() - start, 4)


def run(tree_path, numeric_hints_path, output, repeats):
    raw, need, base, codebook, _, _ = read_lean_pilot(tree_path)
    assert base == BASE and need == 10 and numeric_check(BASE)
    assert len(codebook) == len(set(codebook)) == 285 and codebook == tuple(sorted(codebook))
    pool = tuple(range(len(codebook)))
    indexed = translated(raw, {row: i for i, row in enumerate(codebook)})
    table = ConflictTable(codebook)
    start = process_time()
    hints = generate(table, indexed, (), pool)
    generated = round(process_time() - start, 4)
    entries = table.entries
    table.certify()
    minimal_seconds = benchmark(table.certify_minimal, 1)
    count = replay_cache(entries, indexed, hints, need, (), pool)
    old_hints = read_numeric_hints(numeric_hints_path)
    old_stats = Counter()
    replay(raw, old_hints, need, base, codebook, old_stats, lambda: None)
    assert old_stats["bytes"] == count

    def replay_old():
        replay(raw, old_hints, need, base, codebook, Counter(), lambda: None)

    def replay_indexed():
        assert replay_cache(entries, indexed, hints, need, (), pool) == count

    return {
        "namespace": NAMESPACE, "queries": count, "address_count": len(codebook), "width": WIDTH,
        "entries": len(entries), "entry_sizes": dict(sorted(Counter(len(e.addresses) for e in entries).items())),
        "coverage_sizes": dict(sorted(table.cover_sizes.items())), "reused": table.reused,
        "max_table_index": len(entries) - 1,
        "generated_cpu_seconds": generated, "minimality_audit_cpu_seconds": minimal_seconds, "repeats": repeats,
        "numeric_replay_cpu_seconds": benchmark(replay_old, repeats),
        "cache_validation_cpu_seconds": benchmark(table.certify, repeats),
        "indexed_replay_cpu_seconds": benchmark(replay_indexed, repeats),
        "numeric_tape_bytes": packed_bytes(old_hints), "indexed_tape_bytes": packed_bytes(hints),
        "numeric_hints_lean_bytes": numeric_hints_path.stat().st_size,
        "indexed_lean_bytes": write_lean(output, codebook, need, indexed, entries, hints),
    }


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--tree", type=Path, required=True)
    parser.add_argument("--numeric-hints", type=Path, required=True)
    parser.add_argument("--lean", type=Path, required=True)
    parser.add_argument("--repeats", type=int, default=16)
    args = parser.parse_args()
    if not 1 <= args.repeats <= 64:
        parser.error("replay repeats must be 1 to 64")
    print(json.dumps(run(args.tree, args.numeric_hints, args.lean, args.repeats)))
