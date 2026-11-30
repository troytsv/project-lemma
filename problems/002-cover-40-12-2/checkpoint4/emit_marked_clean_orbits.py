"""Generate one or more marked clean-orbit certificates without Lean evaluation."""

import argparse
from collections import Counter
from hashlib import sha256
from io import BytesIO
from itertools import combinations
import json
from pathlib import Path
from time import process_time
from zipfile import ZIP_DEFLATED, ZIP_STORED, ZipFile, ZipInfo

from emit_case4_clean_orbits import automorphisms, build_branch, emit_branch, move, write_catalogue
from emit_layout_hint_chunks import FORMAT, layout_parameters, unpack_tapes
from full_color_tree_planner import LimitReached, WitnessFound, load_native as native_row_test, tree_from_json
from sample_color_search import CASES
from sample_color_tree_planner import Tree, independent_groups, numeric_check
from sample_hint_tapes import choose_hint, generate, load_native as native_hint_choice, reject_at, replay


NEW_CASES = tuple(case for case in range(1, len(CASES)) if case != 4)
FROZEN_FORMAT = "lemma-marked-clean-orbits-v1"


def clean_catalogue(case, base, pool):
    d, fixed = CASES[case]
    marked = tuple(range(2, 5)) if d == 3 else tuple(range(d))
    maps = automorphisms(fixed, marked)
    raw = [m for m in pool if all((m & fixed[j]).bit_count() == 1 for j in marked)]
    viable = [m for m in raw if numeric_check((m, *base))]
    viable_set = set(viable)
    failures = [(m, choose_hint((m, *base))) for m in raw if m not in viable_set]
    assert all(reject_at((m, *base), hint) for m, hint in failures)
    classes = {}
    normalizations = []
    for m in viable:
        rep, columns, lines = min((move(m, columns), columns, lines) for columns, lines in maps)
        assert rep in viable_set and move(m, columns) == rep
        assert all((i in marked) == (lines[i] in marked) for i in range(5))
        classes.setdefault(rep, []).append(m)
        normalizations.append((m, rep, columns, lines))
    assert list(classes) == sorted(classes) and all(rep == rows[0] for rep, rows in classes.items())
    return {"automorphisms": len(maps), "raw_clean": raw, "viable": viable, "unary_rejects": failures,
            "classes": classes, "normalization": normalizations}


def terminal_colors(base, pool, target, test):
    if len(pool) < target:
        return [[m] for m in pool]
    graph = [0] * len(pool)
    for i, j in combinations(range(len(pool)), 2):
        if test((pool[i], pool[j], *base)):
            graph[i] |= 1 << j
            graph[j] |= 1 << i
    colors = min((independent_groups(pool, graph, mode) for mode in range(3)), key=len)
    return colors if len(colors) < target else None


def emit_terminal(case, out, base, pool, target, colors, gone):
    tree = Tree(colors, [])
    checked = Counter()
    hints = generate(tree, tuple(base), tuple(pool), choose_hint, Counter(), lambda: None)
    replay(tree, hints, target, tuple(base), tuple(pool), checked, lambda: None)
    stem = f"TwentySampleLayout{case}OrbitTerminal"
    namespace = f"CoverForty.TwentySample.ColorTree.Layout{case}OrbitTerminal"
    source = (
        "import TwentySampleHintTransfer\n\n"
        f"namespace {namespace}\nopen CoverForty.TwentySample\n\n"
        f"def base : List Nat := {base}\n"
        f"def pool : List Nat := {pool}\n"
        f"def tree : Tree := .node {colors} []\n"
        f"def hints : Hints := .node {hex(hints.tape)} []\n\n"
        "set_option maxRecDepth 100000 in\nset_option maxHeartbeats 0 in\n"
        f"theorem checked : hintCheck rejectAt {target} base pool tree hints = true := by decide +kernel\n"
        f"theorem empty : EmptyPacking {target} base pool := empty_of_hints checked\n\n"
        f"end {namespace}\n"
    ).encode()
    (out / f"{stem}.lean").write_bytes(source)
    return {"module": stem, "pool": pool, "target": target, "assumed_gone": sorted(gone),
            "colors": colors, "queries": checked["bytes"],
            "source_bytes": len(source), "source_sha256": sha256(source).hexdigest()}


def context(rep, classes, base, pool):
    gone = sorted(m for r, orbit in classes.items() if r < rep for m in orbit)
    gone_set = set(gone)
    return gone, [rep, *base], [m for m in pool if m != rep and m not in gone_set]


def reemit(path, output, case, branch_args, cap=None, stats=None):
    raw_archive = path.read_bytes() if isinstance(path, Path) else path.getvalue()
    with ZipFile(BytesIO(raw_archive)) as archive:
        meta = json.loads(archive.read("metadata.json"))
        data, tapes = archive.read("tree.json"), archive.read("hints.bin")
    if meta["format"] != FORMAT or meta["case"] != case:
        raise ValueError("branch archive has incorrect format or case")
    if sha256(data).hexdigest() != meta["tree_sha256"] or sha256(tapes).hexdigest() != meta["tapes_sha256"]:
        raise ValueError("branch archive payload hash mismatch")
    raw = json.loads(data)
    target, rep, gone, fixed, pool = branch_args
    if (raw["case"], raw["need"], raw["required"], raw["assumed_gone"], raw["base"], raw["pool"]) != (
            case, target, rep, gone, fixed, pool):
        raise ValueError("branch archive does not match exact layout context")
    tree = tree_from_json(raw["tree"])
    selected_cap = meta["query_cap"] if cap is None else cap
    frozen = raw_archive if selected_cap == meta["query_cap"] else None
    return emit_branch(output, raw, tree, unpack_tapes(tree, tapes), selected_cap, stats, frozen)


def freeze_case(directory, output):
    plans = list(directory.glob("case*-clean-orbits.json"))
    if len(plans) != 1:
        raise ValueError("expected a single completed case plan in the input directory")
    plan_bytes = plans[0].read_bytes()
    plan = json.loads(plan_bytes)
    case = plan["case"]
    catalogue = directory / f"{plan['catalogue_module']}.lean"
    terminal = directory / f"{plan['terminal']['module']}.lean"
    payload = [("plan.json", plan_bytes, ZIP_DEFLATED)]
    for name, source, expected in (
        ("catalogue.lean", catalogue, plan["catalogue_sha256"]),
        ("terminal.lean", terminal, plan["terminal"]["source_sha256"]),
    ):
        data = source.read_bytes()
        if sha256(data).hexdigest() != expected:
            raise ValueError(f"{source} does not match the plan digest")
        payload.append((name, data, ZIP_DEFLATED))
    for branch in plan["branches"]:
        rep = branch["required"]
        data = (directory / f"orbit{rep}" / "frozen-inputs.zip").read_bytes()
        if sha256(data).hexdigest() != branch["archive_sha256"]:
            raise ValueError(f"branch {rep} does not match the plan digest")
        payload.append((f"branches/{rep}.zip", data, ZIP_STORED))
    meta = json.dumps({"format": FROZEN_FORMAT, "case": case, "plan_sha256": sha256(plan_bytes).hexdigest()},
                      indent=2).encode() + b"\n"
    buffer = BytesIO()
    with ZipFile(buffer, "w") as archive:
        for name, data, compression in [("metadata.json", meta, ZIP_DEFLATED), *payload]:
            info = ZipInfo(name, (1980, 1, 1, 0, 0, 0))
            archive.writestr(info, data, compress_type=compression, compresslevel=9)
    frozen = buffer.getvalue()
    output.parent.mkdir(parents=True, exist_ok=True)
    if output.exists() and output.read_bytes() != frozen:
        raise ValueError("destination already holds a different frozen certificate")
    if not output.exists():
        output.write_bytes(frozen)
    return {"case": case, "status": "frozen", "branches": len(plan["branches"]),
            "bytes": len(frozen), "sha256": sha256(frozen).hexdigest()}


def thaw_case(path, output, expected_digest):
    start = process_time()
    frozen = path.read_bytes()
    digest = sha256(frozen).hexdigest()
    if expected_digest is not None and digest != expected_digest.lower():
        raise ValueError("frozen certificate SHA-256 mismatch")
    with ZipFile(BytesIO(frozen)) as archive:
        meta = json.loads(archive.read("metadata.json"))
        plan_data = archive.read("plan.json")
        if meta["format"] != FROZEN_FORMAT or sha256(plan_data).hexdigest() != meta["plan_sha256"]:
            raise ValueError("invalid frozen plan metadata")
        plan = json.loads(plan_data)
        case = plan["case"]
        if case != meta["case"]:
            raise ValueError("frozen case mismatch")
        need, base, pool = layout_parameters(case)
        d, _ = CASES[case]
        catalogue_name, terminal_name = f"TwentySampleLayout{case}CleanOrbitData", f"TwentySampleLayout{case}OrbitTerminal"
        if (plan["fixed_base"], plan["catalogue_module"], plan["terminal"]["module"], plan["terminal"]["target"]) != (
                base, catalogue_name, terminal_name, 15 - 3 * d):
            raise ValueError("frozen plan has the wrong fixed base or interface")
        classes = {int(rep): orbit for rep, orbit in plan["catalogue"]["classes"].items()}
        generated = []
        sources = []
        for name, payload, expected in (
            (catalogue_name, "catalogue.lean", plan["catalogue_sha256"]),
            (terminal_name, "terminal.lean", plan["terminal"]["source_sha256"]),
        ):
            data = archive.read(payload)
            if sha256(data).hexdigest() != expected:
                raise ValueError(f"frozen {name} digest mismatch")
            sources.append((name, data))
        branches = []
        gone = set()
        for rep, branch in zip(classes, plan["branches"]):
            removed, physical, candidates = context(rep, classes, base, pool)
            if (rep, removed, physical, candidates, need - 1) != (
                    branch["required"], branch["assumed_gone"], branch["base"], branch["pool"],
                    branch["remaining_target"]):
                raise ValueError(f"frozen branch {rep} does not match the exact case context")
            payload = archive.read(f"branches/{rep}.zip")
            if sha256(payload).hexdigest() != branch["archive_sha256"]:
                raise ValueError(f"frozen branch {rep} digest mismatch")
            branches.append((rep, branch, payload, removed, physical, candidates))
            gone.update(classes[rep])
        if len(branches) != len(plan["branches"]) or plan["terminal"]["pool"] != [
                m for m in plan["catalogue"]["viable"] if m not in gone]:
            raise ValueError("frozen terminal pool does not match the remaining clean masks")
        out = output / f"case{case}"
        out.mkdir(parents=True, exist_ok=True)
        for name, data in sources:
            (out / f"{name}.lean").write_bytes(data)
        for rep, branch, payload, removed, physical, candidates in branches:
            build = reemit(BytesIO(payload), out, case, (need - 1, rep, removed, physical, candidates))
            if build["archive_sha256"] != branch["archive_sha256"] or build["final_module"] != branch["final_module"]:
                raise ValueError(f"rehydrated branch {rep} changed its frozen identity")
            generated.extend(build["modules"])
        (out / f"case{case}-clean-orbits.json").write_bytes(plan_data)
    return {"case": case, "status": "rehydrated", "branches": len(branches),
            "lean_modules": 2 + len(generated), "archive_sha256": digest,
            "cpu_seconds": round(process_time() - start, 4)}


def thaw_index(path, output):
    index = json.loads(path.read_bytes())
    if index["format"] != FROZEN_FORMAT:
        raise ValueError("invalid orbit archive index format")
    expected = sorted(index["cases"], key=lambda item: item["case"])
    if [item["case"] for item in expected] != list(range(1, len(CASES))):
        raise ValueError("orbit index must cover exactly cases 1 to 15")
    for item in expected:
        name = f"case{item['case']:02}.zip"
        if item["archive"] != name:
            raise ValueError("archive index has a noncanonical file name")
        result = thaw_case(path.with_name(name), output, item["sha256"])
        if result["case"] != item["case"] or result["branches"] != item["branches"]:
            raise ValueError("archive index case or branch count mismatch")
        print(json.dumps(result), flush=True)


def write_index(directory, output):
    cases = []
    for case in range(1, len(CASES)):
        name = f"case{case:02}.zip"
        data = (directory / name).read_bytes()
        with ZipFile(BytesIO(data)) as archive:
            meta = json.loads(archive.read("metadata.json"))
            plan_data = archive.read("plan.json")
            if (meta["format"], meta["case"], meta["plan_sha256"]) != (
                    FROZEN_FORMAT, case, sha256(plan_data).hexdigest()):
                raise ValueError(f"invalid metadata in {name}")
            plan = json.loads(plan_data)
        if plan["case"] != case:
            raise ValueError(f"wrong layout in {name}")
        branches, terminal = plan["branches"], plan["terminal"]
        cases.append({
            "case": case, "archive": name, "sha256": sha256(data).hexdigest(), "bytes": len(data),
            "branches": len(branches), "nodes": sum(b["nodes"] for b in branches),
            "queries": sum(b["queries"] for b in branches) + terminal.get("queries", int("hint" in terminal)),
            "terminal_pool": len(terminal["pool"]), "generation_cpu_seconds": plan["total_cpu_seconds"],
        })
    index = {"format": FROZEN_FORMAT, "cases": cases}
    output.write_text(json.dumps(index, indent=2) + "\n", encoding="utf-8", newline="\n")
    return {key: sum(c[key] for c in cases) for key in ("bytes", "branches", "nodes", "queries")}


def run_case(case, output, cap, cpu_seconds, test, choose, resume):
    start = process_time()
    need, base, pool = layout_parameters(case)
    d, _ = CASES[case]
    data = clean_catalogue(case, base, pool)
    out = output / f"case{case}"
    out.mkdir(parents=True, exist_ok=True)
    catalogue_module = f"TwentySampleLayout{case}CleanOrbitData"
    catalogue_path = out / f"{catalogue_module}.lean"
    write_catalogue(catalogue_path, data, case)
    target = 15 - 3 * d
    remaining = data["viable"].copy()
    gone = set()
    branches = []
    for rep, orbit in data["classes"].items():
        colors = terminal_colors(base, remaining, target, test)
        if colors is not None:
            break
        removed, physical, candidates = context(rep, data["classes"], base, pool)
        assert removed == sorted(gone)
        path = out / f"orbit{rep}" / "frozen-inputs.zip"
        if resume and path.exists():
            manifest = path.with_name("manifest.json")
            previous = json.loads(manifest.read_bytes()) if manifest.exists() else {}
            stats = {key: previous[key] for key in (
                "planner_cpu_seconds", "planner_and_replay_cpu_seconds", "live", "max_depth",
                "independent_hint_replay", "hint_tag_counts",
            ) if key in previous}
            branch = reemit(path, out, case, (need - 1, rep, removed, physical, candidates), cap, stats)
        else:
            branch = build_branch(case, rep, need - 1, removed, physical, candidates,
                                  out, cap, test, choose, start + cpu_seconds)
        branches.append(branch)
        gone.update(orbit)
        remaining = [m for m in remaining if m not in gone]
    else:
        assert not remaining
        colors = []
    terminal = emit_terminal(case, out, base, remaining, target, colors, gone)
    result = {
        "case": case, "fixed_base": base, "catalogue_module": catalogue_module, "catalogue": data,
        "catalogue_bytes": catalogue_path.stat().st_size,
        "catalogue_sha256": sha256(catalogue_path.read_bytes()).hexdigest(),
        "branches": [{k: v for k, v in b.items() if k != "modules"} for b in branches],
        "terminal": terminal, "total_cpu_seconds": round(process_time() - start, 4),
    }
    (out / f"case{case}-clean-orbits.json").write_text(json.dumps(result, indent=2) + "\n",
                                                    encoding="utf-8", newline="\n")
    return {
        "case": case, "status": "complete", "automorphisms": data["automorphisms"],
        "raw_clean": len(data["raw_clean"]), "viable": len(data["viable"]),
        "orbits": len(data["classes"]), "branches": len(branches), "terminal_pool": len(remaining),
        "terminal_colors": len(colors), "terminal_queries": terminal["queries"],
        "nodes": sum(b["nodes"] for b in branches),
        "queries": sum(b["queries"] for b in branches) + terminal["queries"],
        "archive_bytes": sum(b["archive_bytes"] for b in branches),
        "lean_modules": 2 + sum(len(b["modules"]) for b in branches),
        "lean_bytes": result["catalogue_bytes"] + terminal["source_bytes"] +
                      sum(m["bytes"] for b in branches for m in b["modules"]),
        "cpu_seconds": result["total_cpu_seconds"],
    }


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    cases = parser.add_mutually_exclusive_group(required=True)
    cases.add_argument("--case", type=int, choices=NEW_CASES, action="append")
    cases.add_argument("--all", action="store_true")
    cases.add_argument("--freeze", type=Path, help="Pack one generated case directory into --output")
    cases.add_argument("--thaw", type=Path, help="Rehydrate one frozen archive under --output without search")
    cases.add_argument("--thaw-index", type=Path, help="Rehydrate every archive in a canonical index")
    cases.add_argument("--index", type=Path, help="Index the 15 canonical archives in this directory")
    parser.add_argument("--output", type=Path, required=True)
    parser.add_argument("--native-row", type=Path)
    parser.add_argument("--native-hints", type=Path)
    parser.add_argument("--cap", type=int, default=50000)
    parser.add_argument("--seconds", type=float, default=180, help="Per-layout planning and replay CPU limit")
    parser.add_argument("--resume", action="store_true")
    parser.add_argument("--sha256", help="Expected outer digest for --thaw")
    args = parser.parse_args()
    if args.cap < 1 or not 0 < args.seconds <= 600:
        parser.error("use a positive query cap and at most 600 CPU seconds per layout")
    if args.sha256 and not args.thaw:
        parser.error("--sha256 requires --thaw")
    if args.thaw_index:
        thaw_index(args.thaw_index, args.output)
        raise SystemExit
    if args.index:
        print(json.dumps(write_index(args.index, args.output)))
        raise SystemExit
    if args.freeze or args.thaw:
        result = freeze_case(args.freeze, args.output) if args.freeze else thaw_case(args.thaw, args.output, args.sha256)
        print(json.dumps(result))
        raise SystemExit
    test = native_row_test(args.native_row) if args.native_row else numeric_check
    choose = native_hint_choice(args.native_hints) if args.native_hints else choose_hint
    failed = False
    for case in NEW_CASES if args.all else dict.fromkeys(args.case):
        try:
            result = run_case(case, args.output, args.cap, args.seconds, test, choose, args.resume)
        except (LimitReached, TimeoutError):
            result = {"case": case, "status": "cutoff"}
        except WitnessFound as witness:
            result = {"case": case, "status": "witness", "rows": witness.args[0]}
        print(json.dumps(result), flush=True)
        failed |= result["status"] != "complete"
    raise SystemExit(int(failed))
