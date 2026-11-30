"""Plan, replay, and emit one alternative one-axis quota certificate."""

import argparse
from collections import Counter
from dataclasses import dataclass
from hashlib import sha256
from itertools import combinations
import json
from pathlib import Path
from time import process_time
from zipfile import ZipFile

from emit_layout_hint_chunks import Emitter, LIMITS, Node, archive_bytes, pack_tapes, unpack_tapes
from full_color_tree_planner import FullPlanner, load_native as native_row_test
from sample_color_tree_planner import independent_groups, numeric_check
from sample_hint_tapes import Hints, choose_hint, load_native as native_hint, queries, reject_at


@dataclass
class QuotaNode:
    axis: int | None
    dirty: list
    colors: list
    children: list


def split_score(groups, limit):
    colors = groups[:limit]
    exceptions = sorted(m for group in groups[limit:] for m in group)
    pairs = sum(len(group) * (len(group) - 1) // 2 for group in colors)
    return (len(exceptions), pairs, len(groups)), colors, exceptions


def child_pool(colors, roots, dirty, x):
    live = [m for color in colors for m in color] + roots + dirty
    root_set = set(roots)
    return tuple(m for m in live if m not in root_set or x < m)


class QuotaPlanner(FullPlanner):
    def visit(self, need, base, pool, allowed=None, earlier=None, depth=0):
        self.check_time()
        if self.counts.nodes >= self.max_nodes:
            raise ValueError("quota planner reached its node limit")
        self.counts.nodes += 1
        self.counts.depth = max(self.counts.depth, depth)
        if need < 1:
            raise ValueError(f"quota planner reached a valid full sample: {base}")
        live = tuple(m for m in pool if self.test((m, *base))) if allowed is None else tuple(
            m for m in pool if m in allowed)
        if len(live) < need:
            return QuotaNode(None, [], [[m] for m in live], [])
        graph = [0] * len(live)
        neighbors = {row: set() for row in live}
        for i, j in combinations(range(len(live)), 2):
            x, y = live[i], live[j]
            if earlier is not None and y not in earlier[x]:
                continue
            if self.test((x, y, *base)):
                graph[i] |= 1 << j
                graph[j] |= 1 << i
                neighbors[x].add(y)
                neighbors[y].add(x)

        baseline = min((independent_groups(live, graph, mode) for mode in range(3)),
                       key=lambda groups: split_score(groups, need - 1)[0])
        score, colors, roots = split_score(baseline, need - 1)
        chosen, dirty = None, []
        projections = set()
        for axis in sorted(set(base)):
            room = 8 - sum(max(0, (axis & row).bit_count() - 1) for row in base)
            assert room >= 0
            threshold = need - room
            if threshold <= 0:
                continue
            clean = tuple(i for i, row in enumerate(live) if (axis & row).bit_count() == 1)
            if len(clean) == len(live) or (clean, threshold) in projections:
                continue
            projections.add((clean, threshold))
            projected = tuple(live[i] for i in clean)
            retained = [[m for m in group if (m & axis).bit_count() == 1] for group in baseline]
            candidates = [
                [[m] for m in projected],
                sorted((g for g in retained if g), key=lambda g: (-len(g), g)),
            ]
            if len(projected) >= threshold and score[0] > 0:
                pgraph = [sum(1 << j for j, original in enumerate(clean) if graph[i] & (1 << original))
                          for i in clean]
                candidates.extend(independent_groups(projected, pgraph, mode) for mode in (0, 2))
            for groups in candidates:
                trial, tried_colors, tried_roots = split_score(groups, threshold - 1)
                if trial < score:
                    score, colors, roots = trial, tried_colors, tried_roots
                    chosen = axis
                    dirty = [m for m in live if (m & axis).bit_count() > 1]
        assert sorted([m for group in colors for m in group] + roots + dirty) == sorted(live)
        children = [(x, self.visit(need - 1, (x, *base), child_pool(colors, roots, dirty, x),
                                   neighbors[x], neighbors, depth + 1)) for x in roots]
        return QuotaNode(chosen, dirty, colors, children)


def emit_hints(tree, base, pool, choose, stats, check_time):
    check_time()
    roots = [x for x, _ in tree.children]
    tape = bytearray()
    for rows in queries(base, pool, tree.colors, roots + tree.dirty):
        tape.append(choose(rows))
    stats["queries"] += len(tape)
    stats["nodes"] += 1
    stats["quota_nodes"] += tree.axis is not None
    return Hints(int.from_bytes(tape, "little"), [
        emit_hints(child, (x, *base), child_pool(tree.colors, roots, tree.dirty, x), choose, stats, check_time)
        for x, child in tree.children
    ])


def verify(tree, hints, need, base, pool, check_time):
    check_time()
    assert need > 0 and len(hints.children) == len(tree.children)
    roots = [x for x, _ in tree.children]
    axis, dirty = tree.axis, tree.dirty
    if axis is None:
        assert not dirty
        room = 0
    else:
        assert axis in base and all((axis & m).bit_count() > 1 for m in dirty)
        room = max(0, 8 - sum(max(0, (axis & m).bit_count() - 1) for m in base))
    assert len(tree.colors) + room < need
    selected = {m for c in tree.colors for m in c} | set(roots) | set(dirty)
    assert selected == {m for m in pool if numeric_check((m, *base))}
    tape = hints.tape
    checks = 0

    def consume(rows):
        nonlocal tape, checks
        assert reject_at(rows, tape & 255)
        tape >>= 8
        checks += 1

    for m in pool:
        if m not in selected:
            consume((m, *base))
    for color in tree.colors:
        for i, x in enumerate(color):
            for y in color[i + 1:]:
                if x != y:
                    consume((x, y, *base))
    assert tape == 0
    live = tuple(m for c in tree.colors for m in c) + tuple(roots) + tuple(dirty)
    for (x, child), sub in zip(tree.children, hints.children, strict=True):
        remainder = tuple(m for m in live if m > x or m not in roots)
        checks += verify(child, sub, need - 1, (x, *base), remainder, check_time)
    return checks


def raw_tree(tree):
    return [tree.axis, tree.dirty, tree.colors, [[m, raw_tree(child)] for m, child in tree.children]]


def read_tree(raw):
    axis, dirty, colors, children = raw
    return QuotaNode(axis, dirty, colors, [(m, read_tree(child)) for m, child in children])


@dataclass
class SizedQuotaNode(Node):
    axis: int | None
    dirty: list


def sized(tree, hints, need, pool, path=()):
    roots = [x for x, _ in tree.children]
    local = sum(1 for _ in queries((), pool, tree.colors, roots + tree.dirty))
    children = [
        sized(child, child_hints, need - 1, child_pool(tree.colors, roots, tree.dirty, x), (*path, x))
        for (x, child), child_hints in zip(tree.children, hints.children, strict=True)
    ]
    return SizedQuotaNode(path, need, tree.colors, tuple(roots), hints.tape, children,
                         local, local + sum(child.queries for child in children),
                         1 + sum(child.nodes for child in children), tree.axis, tree.dirty)


def lean_axis(axis):
    return "none" if axis is None else f"(some {axis})"


class QuotaEmitter(Emitter):
    def __init__(self, output, raw, cap):
        case, rep = raw["case"], raw["required"]
        super().__init__(output, case, raw["base"], raw["pool"], cap, 8, full_domain=False)
        self.stem = f"TwentySampleLayout{case}Orbit{rep}"
        self.namespace = f"CoverForty.TwentySample.ColorTree.Layout{case}Orbit{rep}"

    def context(self, node, parent):
        here = node.suffix
        name = f"{self.stem}{node.module_suffix}RootData"
        if parent is None:
            imports = ["TwentySampleQuotaHints"]
            base, pool = str(self.base), str(self.pool)
        else:
            imports = [f"{self.stem}{parent.module_suffix}RootData"]
            before, root = parent.suffix, node.path[-1]
            base = f"{root} :: base{before}"
            pool = f"QuotaTree.childPool colors{before} roots{before} dirty{before} {root}"
        body = (
            f"def need{here} : Nat := {node.need}\n"
            f"def base{here} : List Nat := {base}\n"
            f"def pool{here} : List Nat := {pool}\n"
            f"def axis{here} : Option Nat := {lean_axis(node.axis)}\n"
            f"def dirty{here} : List Nat := {node.dirty}\n"
            f"def colors{here} : List (List Nat) := {node.colors}\n"
            f"def roots{here} : List Nat := {list(node.roots)}\n"
            f"def tape{here} : Nat := {hex(node.tape)}\n"
        )
        self.write(name, imports, body)
        return name

    def terms(self, node, hints):
        stem = ("hints" if hints else "tree") + node.suffix
        dtype = "Hints" if hints else "QuotaTree.Tree"
        parts = []

        def expression(current, indent):
            data = hex(current.tape) if hints else f"{lean_axis(current.axis)} {current.dirty} {current.colors}"
            if not current.children:
                return f".node {data} []"
            refs = []
            for x, child in zip(current.roots, current.children, strict=True):
                if current.nodes > 60:
                    term = expression(child, 2)
                    ref = f"{stem}Part{len(parts)}"
                    parts.append(f"{LIMITS}private def {ref} : {dtype} :=\n  {term}\n")
                else:
                    ref = expression(child, indent + 2)
                refs.append(ref if hints else f"({x}, {ref})")
            space = " " * indent
            return f".node {data} [\n" + ",\n".join(space + "  " + r for r in refs) + f"\n{space}]"

        expr = expression(node, 2)
        return "\n".join([*parts, f"{LIMITS}def {stem} : {dtype} :=\n  {expr}\n"])

    def batch(self, parent, context, batch, index):
        name = f"{self.stem}{parent.module_suffix}Chunk{index:02}"
        before = parent.suffix
        terms = []
        for child in batch:
            here, root = child.suffix, child.path[-1]
            terms.extend((
                self.terms(child, False), self.terms(child, True),
                f"{LIMITS}theorem checked{here} :\n"
                f"    QuotaTree.hintCheck rejectAt {child.need} ({root} :: base{before})\n"
                f"      (QuotaTree.childPool colors{before} roots{before} dirty{before} {root})\n"
                f"      tree{here} hints{here} = true := by decide +kernel\n",
            ))
        self.write(name, [context], "\n".join(terms), sum(child.queries for child in batch),
                   tuple(child.path for child in batch))
        return name

    def assemble(self, node, parent=None):
        if node.local_queries > self.cap:
            raise ValueError(f"local quota tape exceeds cap at {node.path}")
        context = self.context(node, parent)
        light = [c for c in node.children if c.queries <= self.cap]
        heavy = [c for c in node.children if c.queries > self.cap]
        imports = [context]
        imports.extend(self.batch(node, context, batch, idx) for idx, batch in enumerate(self.partition(light)))
        imports.extend(self.assemble(child, node) for child in heavy)
        here = node.suffix
        trees = ",\n   ".join(f"({c.path[-1]}, tree{c.suffix})" for c in node.children)
        hints = ",\n   ".join(f"hints{c.suffix}" for c in node.children)
        checked = "".join(f".cons checked{c.suffix} (" for c in node.children) + ".nil" + ")" * len(node.children)
        body = (
            f"{LIMITS}def childTrees{here} : List (Nat × QuotaTree.Tree) :=\n  [{trees}]\n\n"
            f"{LIMITS}def childTapes{here} : List Hints :=\n  [{hints}]\n\n"
            f"def tree{here} : QuotaTree.Tree := .node axis{here} dirty{here} colors{here} childTrees{here}\n"
            f"def hints{here} : Hints := .node tape{here} childTapes{here}\n\n"
            f"{LIMITS}theorem localChecked{here} :\n"
            f"    QuotaTree.hintLocal rejectAt {node.need - 1} base{here} pool{here} axis{here} "
            f"dirty{here} colors{here} roots{here} tape{here} = true := by decide +kernel\n\n"
            f"{LIMITS}theorem checked{here} :\n"
            f"    QuotaTree.hintCheck rejectAt {node.need} base{here} pool{here} tree{here} hints{here} = true := by\n"
            f"  have keys : childTrees{here}.map Prod.fst = roots{here} := rfl\n"
            f"  refine QuotaTree.hintCheck_assemble rejectAt {node.need - 1} base{here} pool{here} "
            f"axis{here} dirty{here} colors{here}\n"
            f"    childTrees{here} tape{here} childTapes{here} ?_ ?_\n"
            f"  · rw [keys]\n    exact localChecked{here}\n"
            f"  · rw [keys]\n    exact {checked}\n"
        )
        if parent is None:
            body += f"\ntheorem empty : EmptyPacking {node.need} base pool := QuotaTree.empty_of_hints checked\n"
        name = f"{self.stem}{node.module_suffix}Assemble"
        self.write(name, imports, body, node.local_queries, (node.path,))
        return name


def write_chunks(output, raw, tree, hints, cap):
    certificate = sized(tree, hints, raw["need"], tuple(raw["pool"]))
    emitter = QuotaEmitter(output, raw, cap)
    final = emitter.assemble(certificate)
    return {"final_module": final, "modules": emitter.records, "queries": certificate.queries,
            "nodes": certificate.nodes}


def render_tree(tree):
    axis = "none" if tree.axis is None else f"(some {tree.axis})"
    children = ", ".join(f"({x}, {render_tree(c)})" for x, c in tree.children)
    return f".node {axis} {tree.dirty} {tree.colors} [{children}]"


def render_hints(hints):
    children = ", ".join(render_hints(h) for h in hints.children)
    return f".node {hex(hints.tape)} [{children}]"


def write_pilot(output, case, root, branch, tree, hints):
    module = f"TwentySampleLayout{case}Quota{root}"
    namespace = f"CoverForty.TwentySample.ColorTree.Layout{case}Quota{root}"
    source = (
        "import TwentySampleQuotaHints\n\n"
        f"namespace {namespace}\nopen CoverForty.TwentySample\n\n"
        f"def base : List Nat := {branch['base']}\n"
        f"def pool : List Nat := {branch['pool']}\n\n"
        "set_option maxRecDepth 100000\nset_option maxHeartbeats 0\n"
        f"def tree : QuotaTree.Tree := {render_tree(tree)}\n"
        f"def hints : Hints := {render_hints(hints)}\n\n"
        f"theorem checked : QuotaTree.hintCheck rejectAt {branch['remaining_target']} base pool tree hints = true := by\n"
        "  decide +kernel\n"
        f"theorem empty : EmptyPacking {branch['remaining_target']} base pool := QuotaTree.empty_of_hints checked\n"
        f"\nend {namespace}\n"
    ).encode()
    (output / f"{module}.lean").write_bytes(source)
    return module, len(source), sha256(source).hexdigest()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--plan", type=Path, required=True)
    parser.add_argument("--required", type=int, required=True)
    parser.add_argument("--output", type=Path, required=True)
    parser.add_argument("--native-row", type=Path)
    parser.add_argument("--native-hints", type=Path)
    parser.add_argument("--seconds", type=float, default=60)
    parser.add_argument("--chunks", action="store_true", help="Emit drop-in chunked branch modules")
    parser.add_argument("--archive", type=Path, help="Read a previously frozen quota branch without search")
    parser.add_argument("--cap", type=int, default=50000)
    args = parser.parse_args()
    if not 0 < args.seconds <= 90 or args.cap < 1:
        parser.error("positive pilot CPU bound up to 90 seconds required")
    plan = json.loads(args.plan.read_bytes())
    branch = next(b for b in plan["branches"] if b["required"] == args.required)
    start = process_time()
    need, base, pool = branch["remaining_target"], tuple(branch["base"]), tuple(branch["pool"])
    stats = Counter()
    case, root = plan["case"], args.required
    context = {**{key: branch[key] for key in ("required", "assumed_gone", "base", "pool")},
               "case": case, "need": need, "format": "lemma-quota-tree-v1"}
    cap = args.cap
    if args.archive:
        packed = args.archive.read_bytes()
        with ZipFile(args.archive) as frozen:
            meta = json.loads(frozen.read("metadata.json"))
            tree_data, tapes = frozen.read("tree.json"), frozen.read("hints.bin")
        raw = json.loads(tree_data)
        if (meta["case"] != case or sha256(tree_data).hexdigest() != meta["tree_sha256"] or
                sha256(tapes).hexdigest() != meta["tapes_sha256"] or
                any(raw[key] != value for key, value in context.items())):
            raise ValueError("quota archive does not match the selected branch context")
        cap = meta["query_cap"]
        tree = read_tree(raw["tree"])
        hints = unpack_tapes(tree, tapes)
    else:
        test = native_row_test(args.native_row) if args.native_row else numeric_check
        choose = native_hint(args.native_hints) if args.native_hints else choose_hint
        planner = QuotaPlanner(test, start + args.seconds, 20000)
        tree = planner.visit(need, base, pool)
        hints = emit_hints(tree, base, pool, choose, stats, planner.check_time)
        assert verify(tree, hints, need, base, pool, planner.check_time) == stats["queries"]
        raw = {**context, "tree": raw_tree(tree)}
        packed = archive_bytes(json.dumps(raw, separators=(",", ":")).encode() + b"\n",
                               pack_tapes(hints), case, cap, 8)
    args.output.mkdir(parents=True, exist_ok=True)
    (args.output / "quota-inputs.zip").write_bytes(packed)
    result = {"case": case, "required": root, "baseline_queries": branch["queries"],
              "baseline_archive_sha256": branch["archive_sha256"], **stats,
              "archive_bytes": len(packed), "archive_sha256": sha256(packed).hexdigest()}
    if args.chunks:
        result.update(write_chunks(args.output, raw, tree, hints, cap))
    elif stats["queries"] <= 50000:
        module, size, digest = write_pilot(args.output, case, root, branch, tree, hints)
        result.update(module=module, lean_bytes=size, lean_sha256=digest)
    result["cpu_seconds"] = round(process_time() - start, 4)
    (args.output / "receipt.json").write_text(json.dumps(result, indent=2) + "\n",
                                            encoding="utf-8", newline="\n")
    print(json.dumps(result))


if __name__ == "__main__":
    main()
