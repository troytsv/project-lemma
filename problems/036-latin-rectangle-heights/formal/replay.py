"""Check inputs, rebuild the Latin rectangle proofs, then audit the resulting declarations."""
import argparse
from hashlib import sha256
import json
from pathlib import Path
import re
import sys
import time

MAP_HASH = "92a0cf349950d6fc30757a9095bc2a050fbff018c4f5af73a0115a70aa93159e"
FORMAL = Path(__file__).resolve().parent
ROOT = FORMAL.parents[2]
SHARED = ROOT / "tools/skills/project-lemma-publication/scripts"
SHEET = FORMAL.parent / "Statement.lean"
sys.path[:0] = [str(FORMAL), str(SHARED)]


def load_map():
    # Check these before importing local or shared helpers.
    def checked(path, wanted):
        if not path.is_file() or path.is_symlink():
            raise ValueError(f"unavailable or linked input {path.name}")
        data = path.read_bytes()
        if sha256(data).hexdigest() != wanted:
            raise ValueError(f"changed input {path.name}")
        return data
    doc = json.loads(checked(FORMAL / "proof-map.json", MAP_HASH))
    checked(ROOT / "LICENSE", doc["license"])
    for place, key in ((FORMAL, "files"), (SHARED, "shared")):
        for name, wanted in doc[key].items():
            checked(place / name, wanted)
    for name, wanted in doc["proof"].items():
        checked(FORMAL / (name + ".lean"), wanted)
    return doc


def inputs():
    if not __debug__ or sys.version_info < (3, 10):
        raise ValueError("use Python 3.10+ without -O")
    doc = load_map()
    import lean_tools as t
    import checks, controls, referee, referee_statements
    from lean_tools import require
    pins = doc["proof"]
    modules = referee.module_sources(t.PROBLEM)
    require(len(modules) == 106 and modules.keys() == pins.keys() == doc["declarations"].keys(),
            "unexpected module inventory")
    require(referee_statements.ROOT == ROOT == t.ROOT, "unexpected package root")
    local, upstream = {}, set()
    bad = r"\b(sorry|admit|axiom|unsafe|native_decide|implemented_by|extern|run_cmd|opaque)\b|#(eval|check|print)"
    for name in pins:
        path = modules[name]
        require(path == FORMAL / (name + ".lean"), f"misplaced module {name}")
        require(not re.search(bad, path.read_text(encoding="utf-8")), f"inspect source of {name}")
        deps = set(t.imports(path))
        require(deps & pins.keys() <= local.keys(), f"out of order {name}")
        local[name] = sorted(deps & pins.keys())
        upstream |= deps - pins.keys()
    require(len(upstream) == 29 and all(n.startswith("Mathlib.") for n in upstream), "upstream imports")
    require(len(checks.reachable(local, "PhysicalControl")) == 92, "incomplete original import")
    cr = sorted("/" + p.name + " -text" for p in modules.values() if b"\r" in p.read_bytes())
    attrs = (FORMAL / ".gitattributes").read_text(encoding="utf-8").splitlines()
    require(len(cr) == 13 and attrs[1:] == ["/LICENSE -text", *cr], "line ending exceptions")
    sheet, imports, claims = referee_statements.check_statement(t.PROBLEM)
    require(sheet == SHEET and not sheet.is_symlink() and imports == ["PhysicalControl", "LimitControl", "LimitTracks",
                                                             "MedianLimit", "StripWitness"]
            and len(claims) == 137 and len({c["theorem"] for c in claims}) == 137, "statement inventory")
    require(set().union(*(checks.reachable(local, n) for n in imports)) == pins.keys(), "incomplete proof imports")
    require(sheet.read_bytes() == referee_statements.render(t.PROBLEM, imports, claims).encode("utf-8"),
            "statement bytes")
    edits = json.loads((FORMAL / "alterations.json").read_bytes())
    table = json.loads((FORMAL / "checks.json").read_bytes())
    programs = checks.plans(claims[:124], edits, table, doc["known"])
    track_edits = json.loads((FORMAL / "track-edits.json").read_bytes())
    track_table = json.loads((FORMAL / "track-checks.json").read_bytes())
    require(len({r["id"] for r in edits + track_edits}) == 278, "colliding alteration IDs")
    programs.update(checks.growth_plans(claims[124:130], track_edits, track_table, doc["known"]))
    median_edits = json.loads((FORMAL / "median-edits.json").read_bytes())
    median_table = json.loads((FORMAL / "median-checks.json").read_bytes())
    assignment_edits = json.loads((FORMAL / "assignment-edits.json").read_bytes())
    assignment_table = json.loads((FORMAL / "assignment-checks.json").read_bytes())
    require(len({r["id"] for r in edits + track_edits + median_edits + assignment_edits}) == 304,
            "extended alteration identifiers")
    programs.update(checks.median_plans(claims[130:136], median_edits, median_table, doc["known"]))
    programs.update(checks.assignment_plans(claims[136:], assignment_edits, assignment_table, doc["known"]))
    controls.source_tests(imports, claims, edits, table, doc["known"], programs, track_edits, track_table,
                          median_edits, median_table, assignment_edits, assignment_table)
    spec = json.loads((FORMAL / "paths.json").read_bytes())
    return dict(doc=doc, paths=modules, targets=sorted(upstream), claims=claims, programs=programs,
                spec=spec, statement=t.digest(sheet), logs=controls.log_plan(pins))


def audit(cmd, env, out, data, objects):
    import checks, controls, lean_tools as t
    doc = data["doc"]
    pins = doc["proof"]
    t.check_objects(out, pins, objects)
    full = [*cmd, *t.AUDIT]
    t.reader(cmd, env, out)
    text = t.run([sys.executable, "-E", "-s", "-B", "-X", "utf8", SHARED / "referee_replay.py",
                  FORMAL / "theorem-contracts.json", "--", *full], out, env, out / "referee.log")
    checks.check_referee(text, pins, data["claims"], doc["declarations"])
    print(text, end="", flush=True)
    route = out / "RouteCheck.lean"
    with route.open("xb") as f:
        f.write((FORMAL / "RouteCheck.lean.in").read_bytes())
    trace = t.run([*full, route.name], out, env, out / "route.log")
    counts = checks.check_graph(trace, data["spec"])
    print("PASS local dependencies", counts, flush=True)
    growth = out / "TrackRoutes.lean"
    with growth.open("xb") as f:
        f.write((FORMAL / "TrackRoutes.lean.in").read_bytes())
    track = t.run([*full, growth.name], out, env, out / "tracks.log")
    sizes = checks.check_graph(track, data["spec"]["growth"], growth=True)
    print("PASS growth dependencies", sizes, flush=True)
    median = out / "MedianRoutes.lean"
    with median.open("xb") as f:
        f.write((FORMAL / "MedianRoutes.lean.in").read_bytes())
    lower = t.run([*full, median.name], out, env, out / "bridges.log")
    extras = checks.check_graph(lower, data["spec"]["bridges"], median=True)
    print("PASS median and assignment dependencies", extras, flush=True)
    controls.audit_tests(text, trace, data["spec"], pins, data["claims"], doc["declarations"], track, lower)
    checks.run_negatives(full, env, out, data["programs"], doc["known"])
    controls.application_tests((out / "apply.log").read_text(encoding="utf-8"),
                               data["programs"]["Apply"][1], doc["known"]["apply.log"])
    controls.application_tests((out / "growth/apply.log").read_text(encoding="utf-8"),
                               data["programs"]["growth/Apply"][1], doc["known"]["growth/apply.log"])
    for extra in ("median", "assignment"):
        controls.application_tests((out / extra / "apply.log").read_text(encoding="utf-8"),
                                   data["programs"][extra + "/Apply"][1], doc["known"][extra + "/apply.log"])
    controls.literal_tests(env, out)
    t.require(data == inputs(), "inputs changed during replay")
    t.check_objects(out, pins, objects)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lean", default="lean", help="Lean executable for the pinned toolchain")
    parser.add_argument("--packages", type=Path, default=FORMAL / ".lake/packages")
    mode = parser.add_mutually_exclusive_group(required=True)
    mode.add_argument("--sources", action="store_true", help="only check source inputs and generated cases")
    mode.add_argument("--cache-modules", action="store_true", help="print direct mathlib cache targets")
    mode.add_argument("--preflight", action="store_true", help="also verify local toolchain and package pins")
    mode.add_argument("--output", type=Path, help="fresh replay into a new directory outside formal/")
    args = parser.parse_args()
    start = time.monotonic()
    data = inputs()
    if args.cache_modules:
        print(" ".join(data["targets"]))
        return
    print("PASS proof inputs", MAP_HASH, "statement", data["statement"], flush=True)
    print("PASS 106 module sources, 137 contracts, alteration and statement regression checks")
    if args.sources:
        return
    import lean_tools as t
    binary = str(Path(args.lean).resolve()) if Path(args.lean).is_file() else args.lean
    cmd, env, libs = t.upstream(binary, args.packages.resolve(), data["paths"])
    print("PASS toolchain and nine upstream pins", flush=True)
    if args.preflight:
        return
    out = args.output.resolve()
    t.require(not out.is_relative_to(FORMAL), "output must be outside formal/")
    out.mkdir(exist_ok=False)
    t.require(not any(out.iterdir()), "output directory not empty")
    env = t.isolated(env, out, libs)
    objects = {}
    pins = data["doc"]["proof"]
    for i, name in enumerate(pins, 1):
        begin = time.monotonic()
        sha = t.compile_one(name, cmd, env, out, pins, objects)
        print(f"COMPILED {i}/{len(pins)} {name} {sha} {time.monotonic()-begin:.3f}s", flush=True)
    audit(cmd, env, out, data, objects)
    t.require({p.relative_to(out).as_posix() for p in out.rglob("*.log")} == data["logs"], "incomplete log inventory")
    import checks
    with (out / "verified.json").open("xb") as f:
        f.write(checks.canonical(dict(inputMap=MAP_HASH, statement=data["statement"],
                                      driver=t.digest(Path(__file__)), objects=objects)))
    print(f"PASS fresh Latin rectangle proof and checks in {time.monotonic()-start:.1f}s", flush=True)


if __name__ == "__main__":
    main()
