"""Emit case 4 clean-orbit normalization data and five conditional certificates."""

import argparse
from collections import Counter
from hashlib import sha256
from itertools import combinations, permutations, product
import json
from pathlib import Path
from time import process_time
from zipfile import ZipFile

from emit_layout_hint_chunks import (
    Emitter, archive_bytes, describe, layout_parameters, pack_tapes, unpack_tapes,
)
from full_color_tree_planner import FullPlanner, load_native as native_row_test, tree_from_json, tree_json
from sample_color_search import CASES
from sample_color_tree_planner import Tree, numeric_check
from sample_hint_tapes import choose_hint, generate, load_native as native_hint_choice, reject_at, replay


CASE = 4
REPRESENTATIVES = (432, 928, 1920, 2092, 2352, 6273)
DATA_MODULE = "TwentySampleLayout4CleanOrbitData"


def move(mask, columns):
    return sum(1 << dst for src, dst in enumerate(columns) if mask & (1 << src))


def automorphisms(fixed, marked=(2, 3, 4)):
    cells = [[] for _ in range(32)]
    for col in range(15):
        signature = sum(1 << r for r, row in enumerate(fixed) if row & (1 << col))
        cells[signature].append(col)
    results = []
    singles = tuple(i for i in range(5) if i not in marked)
    for single_images, marked_images in product(permutations(singles), permutations(marked)):
        permutation = dict(zip(singles, single_images, strict=True)) | dict(zip(marked, marked_images, strict=True))
        lines = tuple(permutation[i] for i in range(5))
        targets = [sum(1 << lines[j] for j in range(5) if sig & (1 << j)) for sig in range(32)]
        groups = [(cells[sig], cells[target]) for sig, target in enumerate(targets)]
        if any(len(src) != len(dst) for src, dst in groups):
            continue
        for images in product(*(permutations(dst) for _, dst in groups)):
            columns = [None] * 15
            for (src, _), new in zip(groups, images, strict=True):
                for old, col in zip(src, new, strict=True):
                    columns[old] = col
            assert sorted(columns) == list(range(15))
            assert all(move(row, columns) == fixed[lines[i]] for i, row in enumerate(fixed))
            results.append((tuple(columns), lines))
    assert len(set(results)) == len(results)
    return sorted(results)


def catalogue(base, pool):
    d, fixed = CASES[CASE]
    marks = fixed[2:]
    assert d == len(marks) == 3
    maps = automorphisms(fixed)
    assert len(maps) == 288
    raw = [m for m in pool if all((m & row).bit_count() == 1 for row in marks)]
    viable = [m for m in raw if numeric_check((m, *base))]
    rejected = [(m, choose_hint((m, *base))) for m in raw if m not in viable]
    assert all(reject_at((m, *base), hint) for m, hint in rejected)
    classes = {rep: [] for rep in REPRESENTATIVES}
    normalization = []
    for mask in viable:
        rep, cols, lines = min((move(mask, col), col, line) for col, line in maps)
        assert move(mask, cols) == rep
        classes[rep].append(mask)
        normalization.append((mask, rep, cols, lines))
    assert len(raw) == 79 and len(viable) == 67
    assert [len(values) for values in classes.values()] == [6, 6, 1, 24, 24, 6]
    return {"automorphisms": len(maps), "raw_clean": raw, "viable": viable, "unary_rejects": rejected,
            "classes": classes, "normalization": normalization}


def lean_pairs(rows):
    return "[" + ", ".join(f"({a}, {b})" for a, b in rows) + "]"


def write_catalogue(path, data, case=CASE):
    normalizations = ",\n  ".join(
        f"⟨{m}, {r}, !{list(col)}, !{list(line)}⟩" for m, r, col, line in data["normalization"])
    classes = lean_pairs(data["classes"].items())
    namespace = f"CoverForty.TwentySample.CleanOrbit.Layout{case}"
    path.write_text(
        "import TwentySampleOrbitCatalogue\n\n"
        f"namespace {namespace}\n\n"
        f"def rawClean : List Nat := {data['raw_clean']}\n"
        f"def rejected : List (Nat × Nat) := {lean_pairs(data['unary_rejects'])}\n"
        f"def classes : List (Nat × List Nat) := {classes}\n\n"
        "set_option maxRecDepth 20000 in\n"
        "def normalizations : List OrbitMove := [\n"
        f"  {normalizations}\n]\n\n"
        f"end {namespace}\n",
        encoding="utf-8", newline="\n",
    )


def write_terminal(output, data, base):
    pool = data["classes"][REPRESENTATIVES[-1]]
    assert len(pool) == 6 and all(numeric_check((m, *base)) for m in pool)
    root, *others = pool
    assert all(numeric_check((m, root, *base)) for m in others)
    pair = next(p for p in combinations(others, 2) if not numeric_check((*p, root, *base)))
    colors = [[m] for m in others]
    child_colors = [list(pair), *[[m] for m in others if m not in pair]]
    tree = Tree(colors, [(root, Tree(child_colors, []))])
    tags, checked = Counter(), Counter()
    hints = generate(tree, tuple(base), tuple(pool), choose_hint, tags, lambda: None)
    replay(tree, hints, 6, tuple(base), tuple(pool), checked, lambda: None)
    assert checked["bytes"] == 1
    namespace = "CoverForty.TwentySample.ColorTree.Layout4OrbitTerminal"
    module = "TwentySampleLayout4OrbitTerminal"
    path = output / f"{module}.lean"
    path.write_text(
        "import TwentySampleHintTransfer\n\n"
        f"namespace {namespace}\nopen CoverForty.TwentySample\n\n"
        f"def base : List Nat := {base}\n"
        f"def pool : List Nat := {pool}\n"
        f"def tree : Tree := .node {colors} [({root}, .node {child_colors} [])]\n"
        f"def hints : Hints := .node {hex(hints.tape)} [.node {hex(hints.children[0].tape)} []]\n\n"
        "theorem checked : hintCheck rejectAt 6 base pool tree hints = true := by decide +kernel\n"
        "theorem empty : EmptyPacking 6 base pool := empty_of_hints checked\n\n"
        f"end {namespace}\n",
        encoding="utf-8", newline="\n",
    )
    return {"module": module, "pool": pool, "target": 6, "exception": root,
            "incompatible_pair_after_exception": pair, "hint": hints.children[0].tape,
            "source_bytes": path.stat().st_size, "source_sha256": sha256(path.read_bytes()).hexdigest()}


class OrbitEmitter(Emitter):
    def __init__(self, output, rep, base, pool, cap, case, need):
        super().__init__(output, case, base, pool, cap, 8, full_domain=False)
        self.stem = f"TwentySampleLayout{case}Orbit{rep}"
        self.namespace = f"CoverForty.TwentySample.ColorTree.Layout{case}Orbit{rep}"
        self.need = need

    def write(self, name, imports, body, queries=0, paths=()):
        if name == f"{self.stem}Assemble":
            body += f"\ntheorem empty : EmptyPacking {self.need} base pool := empty_of_hints checked\n"
        super().write(name, imports, body, queries, paths)


def emit_branch(output, raw, tree, hints, cap, stats=None, frozen_archive=None):
    rep, case = raw["required"], raw["case"]
    node = describe(tree, hints, raw["need"], tuple(raw["pool"]))
    out = output / f"orbit{rep}"
    out.mkdir(parents=True, exist_ok=True)
    emitter = OrbitEmitter(out, rep, raw["base"], raw["pool"], cap, case, raw["need"])
    final = emitter.assemble(node)
    data = json.dumps(raw, separators=(",", ":")).encode() + b"\n"
    tapes = pack_tapes(hints)
    archive = archive_bytes(data, tapes, case, cap, 8) if frozen_archive is None else frozen_archive
    (out / "frozen-inputs.zip").write_bytes(archive)
    record = {
        "required": rep, "assumed_gone": raw["assumed_gone"], "pool": raw["pool"],
        "base": raw["base"], "remaining_target": raw["need"],
        "nodes": node.nodes, "queries": node.queries,
        "modules": emitter.records, "final_module": final,
        "tree_sha256": sha256(data).hexdigest(), "tapes_sha256": sha256(tapes).hexdigest(),
        "archive_sha256": sha256(archive).hexdigest(), "archive_bytes": len(archive),
    }
    if stats is not None:
        record.update(stats)
    (out / "manifest.json").write_text(json.dumps(record, indent=2) + "\n", encoding="utf-8", newline="\n")
    return record


def branch_context(rep, data, base, pool):
    earlier = REPRESENTATIVES[:REPRESENTATIVES.index(rep)]
    gone = sorted(m for r in earlier for m in data["classes"][r])
    remaining = [m for m in pool if m != rep and m not in gone]
    return gone, [rep, *base], remaining


def reemit(path, output, cap, catalogue_data, base, pool):
    with ZipFile(path) as archive:
        metadata = json.loads(archive.read("metadata.json"))
        tree_data, tapes = archive.read("tree.json"), archive.read("hints.bin")
    if sha256(tree_data).hexdigest() != metadata["tree_sha256"] or sha256(tapes).hexdigest() != metadata["tapes_sha256"]:
        raise ValueError("branch archive payload hash mismatch")
    raw = json.loads(tree_data)
    if raw["case"] != CASE or raw["need"] != 11 or raw["required"] not in REPRESENTATIVES[:-1]:
        raise ValueError("not a case 4 conditional branch archive")
    expected = branch_context(raw["required"], catalogue_data, base, pool)
    if expected != (raw["assumed_gone"], raw["base"], raw["pool"]):
        raise ValueError("branch archive has the wrong exact pool or physical rows")
    tree = tree_from_json(raw["tree"])
    selected_cap = metadata["query_cap"] if cap is None else cap
    frozen = path.read_bytes() if selected_cap == metadata["query_cap"] else None
    return emit_branch(output, raw, tree, unpack_tapes(tree, tapes), selected_cap, frozen_archive=frozen)


def build_branch(case, rep, need, gone, fixed, candidates, output, cap, test, choose, deadline):
    start = process_time()
    planner = FullPlanner(test, deadline, 100000)
    tree = planner.visit(need, tuple(fixed), tuple(candidates))
    search_time = process_time() - start

    def check_time():
        if process_time() >= deadline:
            raise TimeoutError(f"case {case} conditional hints exceeded CPU allowance")

    tags, verified = Counter(), Counter()
    hints = generate(tree, tuple(fixed), tuple(candidates), choose, tags, check_time)
    replay(tree, hints, need, tuple(fixed), tuple(candidates), verified, check_time)
    raw = {"case": case, "required": rep, "assumed_gone": gone, "need": need,
           "base": fixed, "pool": candidates, "tree": tree_json(tree)}
    stats = {"planner_cpu_seconds": round(search_time, 4),
             "planner_and_replay_cpu_seconds": round(process_time() - start, 4),
             "live": planner.counts.root_live, "max_depth": planner.counts.depth,
             "independent_hint_replay": verified, "hint_tag_counts": tags}
    return emit_branch(output, raw, tree, hints, cap, stats)


def generate_branch(rep, data, base, pool, output, cap, test, choose, deadline):
    gone, fixed, candidates = branch_context(rep, data, base, pool)
    return build_branch(CASE, rep, 11, gone, fixed, candidates, output, cap, test, choose, deadline)


def run(args):
    start = process_time()
    need, base, pool = layout_parameters(CASE)
    assert need == 12
    data = catalogue(base, pool)
    args.output.mkdir(parents=True, exist_ok=True)
    catalogue_path = args.output / f"{DATA_MODULE}.lean"
    write_catalogue(catalogue_path, data)
    terminal = write_terminal(args.output, data, base)
    if args.archive:
        branches = [reemit(args.archive, args.output, args.cap, data, base, pool)]
    else:
        test = native_row_test(args.native_row) if args.native_row else numeric_check
        choose = native_hint_choice(args.native_hints) if args.native_hints else choose_hint
        cap = 50000 if args.cap is None else args.cap
        branches = [
            generate_branch(rep, data, base, pool, args.output, cap, test, choose, start + args.seconds)
            for rep in REPRESENTATIVES[:-1]
        ]
    result = {"case": CASE, "fixed_base": base, "catalogue_module": DATA_MODULE, "catalogue": data,
              "catalogue_bytes": catalogue_path.stat().st_size,
              "catalogue_sha256": sha256(catalogue_path.read_bytes()).hexdigest(),
              "branches": [{k: v for k, v in item.items() if k != "modules"} for item in branches],
              "terminal": terminal,
              "total_cpu_seconds": round(process_time() - start, 4)}
    (args.output / "case4-clean-orbits.json").write_text(json.dumps(result, indent=2) + "\n",
                                                      encoding="utf-8", newline="\n")
    print(json.dumps({
        "branches": [{k: b[k] for k in ("required", "nodes", "queries", "archive_bytes", "archive_sha256")}
                     for b in branches],
        "terminal": terminal, "cpu_seconds": result["total_cpu_seconds"],
    }))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output", type=Path, required=True)
    parser.add_argument("--native-row", type=Path)
    parser.add_argument("--native-hints", type=Path)
    parser.add_argument("--archive", type=Path, help="Re-emit one frozen branch")
    parser.add_argument("--seconds", type=float, default=120)
    parser.add_argument("--cap", type=int, help="Maximum queries per module (default 50000)")
    args = parser.parse_args()
    if not 0 < args.seconds <= 180 or (args.cap is not None and args.cap < 1):
        parser.error("positive chunk limit and CPU budget up to 180 seconds required")
    run(args)
