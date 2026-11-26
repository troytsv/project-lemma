"""Freeze or regenerate independent Lean certificate chunks for one marked layout."""

import argparse
from collections import Counter
from dataclasses import dataclass
from hashlib import sha256
from io import BytesIO
import json
from pathlib import Path
import re
from struct import Struct
from time import process_time
from zipfile import ZIP_DEFLATED, ZipFile, ZipInfo

from full_color_tree_planner import tree_from_json
from sample_color_search import CASES, MASKS
from sample_hint_tapes import (
    Hints, choose_hint, declared_context, generate as generate_hints, load_native, queries, replay,
)


LIMITS = "set_option maxRecDepth 100000 in\nset_option maxHeartbeats 0 in\n"
TAPE_LENGTH = Struct("<I")
FORMAT = "lemma-layout-hint-chunks-v1"


def read_hints(source):
    known = {}
    pattern = r"^(?:private )?def (hints\w*) : Hints :=\n(.*?)(?=^(?:set_option|private def|def|end)\s|\Z)"
    for definition in re.finditer(pattern, source, re.MULTILINE | re.DOTALL):
        tokens = iter(re.findall(r"\.node|0x[0-9a-fA-F]+|hints\w+|[][\x2c]", definition[2]))
        current = next(tokens, None)

        def take(expected=None):
            nonlocal current
            value = current
            if expected is not None and expected != value:
                raise ValueError(f"expected {expected}, found {value}")
            current = next(tokens, None)
            return value

        def parse():
            if current != ".node":
                return known[take()]
            take(".node")
            tape = int(take(), 16)
            take("[")
            children = []
            while current != "]":
                children.append(parse())
                if current == "]":
                    break
                take(",")
            take("]")
            return Hints(tape, children)

        known[definition[1]] = parse()
        if current is not None:
            raise ValueError("trailing hint tokens")
    return known["hints"]


@dataclass
class Node:
    path: tuple
    need: int
    colors: list
    roots: tuple
    tape: int
    children: list
    local_queries: int
    queries: int
    nodes: int

    @property
    def suffix(self):
        return "_".join(map(str, self.path))

    @property
    def module_suffix(self):
        return f"Sub{self.suffix}" if self.path else ""


def describe(tree, hints, need, pool, path=()):
    roots, live = declared_context(tree)
    if need < 1 or len(tree.colors) >= need or len(tree.children) != len(hints.children):
        raise ValueError("invalid certificate shape")
    local = sum(1 for _ in queries((), pool, tree.colors, roots))
    if hints.tape.bit_length() > 8 * local:
        raise ValueError("tape longer than query count")
    children = [
        describe(child, sub, need - 1, tuple(y for y in live if y not in roots or y > root), (*path, root))
        for (root, child), sub in zip(tree.children, hints.children, strict=True)
    ]
    return Node(path, need, tree.colors, roots, hints.tape, children, local,
                local + sum(child.queries for child in children),
                1 + sum(child.nodes for child in children))


class Emitter:
    def __init__(self, output, case, base, pool, cap, max_children, full_domain=True):
        self.output = output
        self.case = case
        self.doubles, self.fixed = CASES[case]
        suffix = "" if full_domain else "Scaffold"
        self.stem = f"TwentySampleLayout{case}{suffix}"
        self.namespace = f"CoverForty.TwentySample.ColorTree.Layout{case}{suffix}"
        self.full_domain = full_domain
        self.base = base
        self.pool = pool
        self.cap = cap
        self.max_children = max_children
        self.records = []

    def write(self, name, imports, body, queries=0, paths=()):
        source = ("".join(f"import {module}\n" for module in imports)
                  + f"\nnamespace {self.namespace}\nopen CoverForty.TwentySample\n\n"
                  + body + f"\nend {self.namespace}\n")
        path = self.output / (name + ".lean")
        data = source.encode("utf-8")
        if not path.exists() or path.read_bytes() != data:
            path.write_bytes(data)
        self.records.append({"module": name, "imports": imports, "queries": queries,
                             "paths": paths, "bytes": len(data),
                             "sha256": sha256(data).hexdigest()})

    def context(self, node, parent):
        here = node.suffix
        name = f"{self.stem}{node.module_suffix}RootData"
        if parent is None:
            imports = ["TwentySampleHintAssemble", "TwentySampleHintTransfer"]
            base, pool = str(self.base), str(self.pool)
        else:
            imports = [f"{self.stem}{parent.module_suffix}RootData"]
            before = parent.suffix
            root = node.path[-1]
            base = f"{root} :: base{before}"
            pool = f"hintChildPool colors{before} roots{before} {root}"
        body = (
            f"def need{here} : Nat := {node.need}\n"
            f"def base{here} : List Nat := {base}\n"
            f"def pool{here} : List Nat := {pool}\n"
            f"def colors{here} : List (List Nat) := {node.colors}\n"
            f"def roots{here} : List Nat := {list(node.roots)}\n"
            f"def tape{here} : Nat := {hex(node.tape)}\n"
        )
        self.write(name, imports, body)
        return name

    def terms(self, node, hints):
        stem = ("hints" if hints else "tree") + node.suffix
        data_type = "Hints" if hints else "Tree"
        parts = []

        def expression(current, indent):
            space = " " * indent
            data = hex(current.tape) if hints else str(current.colors)
            if not current.children:
                return f".node {data} []"
            refs = []
            for root, child in zip(current.roots, current.children, strict=True):
                if current.nodes > 60:
                    term = expression(child, 2)
                    ref = f"{stem}Part{len(parts)}"
                    parts.append(f"{LIMITS}private def {ref} : {data_type} :=\n  {term}\n")
                else:
                    ref = expression(child, indent + 2)
                refs.append(ref if hints else f"({root}, {ref})")
            return (f".node {data} [\n" + ",\n".join(space + "  " + r for r in refs)
                    + f"\n{space}]")

        expr = expression(node, 2)
        return "\n".join([*parts, f"{LIMITS}def {stem} : {data_type} :=\n  {expr}\n"])

    def batch(self, parent, context, batch, index):
        name = f"{self.stem}{parent.module_suffix}Chunk{index:02}"
        before = parent.suffix
        chunks = []
        for child in batch:
            here = child.suffix
            root = child.path[-1]
            chunks.extend((
                self.terms(child, False), self.terms(child, True),
                f"{LIMITS}theorem checked{here} :\n"
                f"    hintCheck rejectAt {child.need} ({root} :: base{before})\n"
                f"      (hintChildPool colors{before} roots{before} {root}) tree{here} hints{here} = true := by\n"
                f"  decide +kernel\n",
            ))
        self.write(name, [context], "\n".join(chunks), sum(child.queries for child in batch),
                   tuple(child.path for child in batch))
        return name

    def partition(self, children):
        batches = []
        pending = []
        total = 0
        for child in children:
            if pending and (total + child.queries > self.cap or len(pending) == self.max_children):
                batches.append(pending)
                pending, total = [], 0
            pending.append(child)
            total += child.queries
        if pending:
            batches.append(pending)
        return batches

    def assemble(self, node, parent=None):
        if node.local_queries > self.cap:
            raise ValueError(f"one local tape exceeds cap at {node.path}")
        context = self.context(node, parent)
        light = [child for child in node.children if child.queries <= self.cap]
        heavy = [child for child in node.children if child.queries > self.cap]
        imports = [context]
        for index, batch in enumerate(self.partition(light)):
            imports.append(self.batch(node, context, batch, index))
        imports.extend(self.assemble(child, node) for child in heavy)
        here = node.suffix
        kids = "\n  [" + ",\n   ".join(f"({c.path[-1]}, tree{c.suffix})" for c in node.children) + "]"
        hints = "\n  [" + ",\n   ".join(f"hints{c.suffix}" for c in node.children) + "]"
        checked = "".join(f".cons checked{c.suffix} (" for c in node.children) + ".nil" + ")" * len(node.children)
        body = (
            f"{LIMITS}def childTrees{here} : List (Nat × Tree) :={kids}\n\n"
            f"{LIMITS}def childTapes{here} : List Hints :={hints}\n\n"
            f"def tree{here} : Tree := .node colors{here} childTrees{here}\n"
            f"def hints{here} : Hints := .node tape{here} childTapes{here}\n\n"
            f"{LIMITS}theorem localChecked{here} :\n"
            f"    hintLocal rejectAt {node.need - 1} base{here} pool{here} colors{here} roots{here} tape{here} = true := by\n"
            f"  decide +kernel\n\n"
            f"{LIMITS}theorem checked{here} : hintCheck rejectAt {node.need} base{here} pool{here} tree{here} hints{here} = true := by\n"
            f"  have keys : childTrees{here}.map Prod.fst = roots{here} := rfl\n"
            f"  refine hintCheck_assemble rejectAt {node.need - 1} base{here} pool{here} colors{here}\n"
            f"    childTrees{here} tape{here} childTapes{here} ?_ ?_\n"
            f"  · rw [keys]\n"
            f"    exact localChecked{here}\n"
            f"  · rw [keys]\n"
            f"    exact {checked}\n"
        )
        if parent is None and self.full_domain:
            final = f"noCase{self.case}"
            body += (
                f"\n{LIMITS}theorem {final} :\n"
                f"    ∀ M, ¬ SampleModel {self.doubles} (!{list(self.fixed)} : Fin 5 → Nat) M := by\n"
                "  apply no_layout_of_empty (by decide) (by decide +kernel) pool\n"
                "  · decide +kernel\n"
                "  · decide +kernel\n"
                "  · exact empty_of_hints checked\n\n"
                f"#print axioms {final}\n"
            )
        name = f"{self.stem}{node.module_suffix}Assemble"
        self.write(name, imports, body, node.local_queries, (node.path,))
        return name


def layout_parameters(case):
    if type(case) is not int or not 0 <= case < len(CASES):
        raise ValueError("unknown case index")
    d, fixed = CASES[case]
    doubled = fixed[2:] if d == 3 else fixed[:d]
    base = [*fixed, *doubled]
    pool = [row for row in MASKS if row not in fixed and all(row & anchor for anchor in fixed)]
    return 15 - d, base, pool


def validate(raw, expected_case):
    case = raw["case"]
    if expected_case is not None and case != expected_case:
        raise ValueError(f"certificate case {case} does not match requested case {expected_case}")
    need, base, pool = layout_parameters(case)
    if (raw["need"], raw["base"], raw["pool"]) != (need, base, pool):
        raise ValueError("certificate does not have the full layout target, physical base and ordered pool")
    return case


def pack_tapes(hints):
    buffer = BytesIO()

    def pack(node):
        encoded = node.tape.to_bytes((node.tape.bit_length() + 7) // 8, "little")
        buffer.write(TAPE_LENGTH.pack(len(encoded)))
        buffer.write(encoded)
        for child in node.children:
            pack(child)

    pack(hints)
    return buffer.getvalue()


def unpack_tapes(tree, data):
    buffer = BytesIO(data)

    def unpack(node):
        header = buffer.read(TAPE_LENGTH.size)
        if len(header) != TAPE_LENGTH.size:
            raise ValueError("truncated tape header")
        length, = TAPE_LENGTH.unpack(header)
        tape = buffer.read(length)
        if len(tape) != length or (tape and tape[-1] == 0):
            raise ValueError("truncated or noncanonical rejection tape")
        return Hints(int.from_bytes(tape, "little"), [unpack(child) for _, child in node.children])

    hints = unpack(tree)
    if buffer.read(1):
        raise ValueError("trailing bytes in tape archive")
    return hints


def archive_bytes(tree_data, tapes, case, cap, max_children):
    metadata = {
        "format": FORMAT, "case": case, "query_cap": cap, "max_children": max_children,
        "tree_sha256": sha256(tree_data).hexdigest(), "tapes_sha256": sha256(tapes).hexdigest(),
    }
    out = BytesIO()
    with ZipFile(out, "w") as z:
        for name, data in (("metadata.json", json.dumps(metadata, indent=2).encode() + b"\n"),
                           ("tree.json", tree_data), ("hints.bin", tapes)):
            info = ZipInfo(name, (1980, 1, 1, 0, 0, 0))
            z.writestr(info, data, compress_type=ZIP_DEFLATED, compresslevel=9)
    return out.getvalue()


def load_archive(path, expected_sha):
    data = path.read_bytes()
    if expected_sha is not None and sha256(data).hexdigest() != expected_sha.lower():
        raise ValueError("frozen archive SHA-256 mismatch")
    with ZipFile(BytesIO(data)) as z:
        if set(z.namelist()) == {"case4-tree.json", "case4-hints.lean"}:
            return z.read("case4-tree.json"), z.read("case4-hints.lean"), None
        metadata = json.loads(z.read("metadata.json"))
        if metadata["format"] != FORMAT:
            raise ValueError("unknown certificate archive format")
        tree_data, tapes = z.read("tree.json"), z.read("hints.bin")
        if (sha256(tree_data).hexdigest(), sha256(tapes).hexdigest()) != (
                metadata["tree_sha256"], metadata["tapes_sha256"]):
            raise ValueError("frozen payload SHA-256 mismatch")
        return tree_data, tapes, metadata


def emit(raw, tree_bytes, tree, hints, out, cap, max_children):
    case = raw["case"]
    node = describe(tree, hints, raw["need"], tuple(raw["pool"]))
    out.mkdir(parents=True, exist_ok=True)
    emitter = Emitter(out, case, raw["base"], raw["pool"], cap, max_children)
    root = emitter.assemble(node)
    tapes = pack_tapes(hints)
    archive = archive_bytes(tree_bytes, tapes, case, cap, max_children)
    (out / "frozen-inputs.zip").write_bytes(archive)
    manifest = {
        "case": case,
        "final_module": root,
        "nodes": node.nodes,
        "queries": node.queries,
        "root_queries": node.local_queries,
        "query_cap": cap,
        "tree_sha256": sha256(tree_bytes).hexdigest(),
        "tapes_sha256": sha256(tapes).hexdigest(),
        "archive_sha256": sha256(archive).hexdigest(),
        "modules": emitter.records,
    }
    (out / "manifest.json").write_text(json.dumps(manifest, indent=2) + "\n", encoding="utf-8", newline="\n")
    print(json.dumps({"final_module": root, "modules": len(emitter.records), "nodes": node.nodes,
                      "queries": node.queries, "largest_module_queries": max(x["queries"] for x in emitter.records)}))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    inputs = parser.add_mutually_exclusive_group(required=True)
    inputs.add_argument("--tree", type=Path)
    inputs.add_argument("--archive", type=Path)
    hints_mode = parser.add_mutually_exclusive_group()
    hints_mode.add_argument("--hints", type=Path)
    hints_mode.add_argument("--plan-hints", action="store_true")
    parser.add_argument("--native-hints", type=Path)
    parser.add_argument("--hint-seconds", type=float, default=180)
    parser.add_argument("--case", type=int, choices=range(len(CASES)))
    parser.add_argument("--sha256", help="Expected SHA-256 of the input archive")
    parser.add_argument("--output", type=Path, required=True)
    parser.add_argument("--cap", type=int)
    parser.add_argument("--max-children", type=int)
    args = parser.parse_args()
    if args.archive:
        if args.hints or args.plan_hints or args.native_hints:
            parser.error("archive already contains the rejection tapes")
        tree_bytes, tape_data, metadata = load_archive(args.archive, args.sha256)
    else:
        if not (args.hints or args.plan_hints):
            parser.error("--tree needs --hints or --plan-hints")
        if args.sha256 or (args.native_hints and not args.plan_hints):
            parser.error("--sha256 requires --archive and --native-hints requires --plan-hints")
        tree_bytes = args.tree.read_bytes()
        tape_data = args.hints.read_bytes() if args.hints else None
        metadata = None
    config = metadata or {"query_cap": 100000, "max_children": 8}
    cap = config["query_cap"] if args.cap is None else args.cap
    max_children = config["max_children"] if args.max_children is None else args.max_children
    if cap < 1 or max_children < 1 or not 0 < args.hint_seconds <= 600:
        parser.error("positive query and child limits required")
    raw = json.loads(tree_bytes)
    case = validate(raw, args.case)
    tree = tree_from_json(raw["tree"])
    if metadata is not None:
        if metadata["case"] != case:
            raise ValueError("archive case metadata does not match tree")
        hints = unpack_tapes(tree, tape_data)
    elif tape_data is not None:
        hints = read_hints(tape_data.decode("utf-8").replace("\r\n", "\n"))
    else:
        deadline = process_time() + args.hint_seconds

        def check_time():
            if process_time() >= deadline:
                raise TimeoutError("hint generation or replay reached its CPU limit")

        choose = load_native(args.native_hints) if args.native_hints else choose_hint
        base, pool = tuple(raw["base"]), tuple(raw["pool"])
        hints = generate_hints(tree, base, pool, choose, Counter(), check_time)
        replay(tree, hints, raw["need"], base, pool, Counter(), check_time)
    emit(raw, tree_bytes, tree, hints, args.output, cap, max_children)
