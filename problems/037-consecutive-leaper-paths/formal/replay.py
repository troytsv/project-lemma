"""Check inputs, rebuild the leaper proofs, then audit the resulting declarations."""
import argparse
from hashlib import sha256
import json
from pathlib import Path
import re
import sys
import time

MAP_HASH = "92f9dcac5e9681000f0d237203b4358375f55e5305488ae825fc84b87d1a015f"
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
    actual = {p.relative_to(FORMAL).as_posix() for p in FORMAL.rglob("*")
              if p.is_file() and p.relative_to(FORMAL).parts[0] not in {".lake", "__pycache__"}}
    expected = {name + ".lean" for name in doc["proof"]} | doc["files"].keys() | {"proof-map.json", "replay.py"}
    if actual != expected:
        raise ValueError(f"untracked or missing formal files: {sorted(actual ^ expected)}")
    return doc


def canonical(data):
    return (json.dumps(data, ensure_ascii=False, indent=2) + "\n").encode("utf-8")


def inputs():
    if not __debug__ or sys.version_info < (3, 10):
        raise ValueError("use Python 3.10+ without -O")
    doc = load_map()
    import checks, controls, routes, referee, referee_statements
    import lean_tools as t
    from lean_tools import require
    pins = doc["proof"]
    modules = referee.module_sources(t.PROBLEM)
    require(len(modules) == len(doc["production"]) + len(doc["comparisons"]) and
            modules.keys() == pins.keys() == doc["declarations"].keys(), "unexpected module inventory")
    require(set(doc["production"]) | set(doc["comparisons"]) == pins.keys(), "module ownership")
    require(referee_statements.ROOT == ROOT == t.ROOT, "unexpected package root")
    controls.distinct(pins, "module")
    local, upstream = {}, set()
    for name in pins:
        path = modules[name]
        require(path == FORMAL / (name + ".lean"), f"misplaced module {name}")
        source = path.read_text(encoding="utf-8")
        require(source.splitlines().count("module") == 1 and
                not re.search(doc["forbidden"], source, re.M), f"inspect source of {name}")
        commands = re.findall(r"^#.*", source, re.M)
        require(commands == (["#print axioms pair_cover", "#print axioms mixed_cover"]
                             if name == "Mixed" else []), f"unexpected commands in {name}")
        deps = t.imports(path)
        require(deps == doc["imports"][name], f"direct import drift for {name}")
        require(set(deps) & pins.keys() <= local.keys(), f"out of order {name}")
        local[name] = sorted(set(deps) & pins.keys())
        if name in doc["production"]:
            require(set(local[name]) <= set(doc["production"]), f"test used by {name}")
        upstream |= set(deps) - pins.keys()
    require(sorted(upstream) == doc["external"] and
            all(n == "Init" or n.startswith("Mathlib.") for n in upstream), "upstream imports")
    require(doc["prints"] == {"Mixed": "".join(
        f"'Zebra.{key}_cover' depends on axioms: [propext, Classical.choice, Quot.sound]\n"
        for key in ("pair", "mixed"))}, "compile-time axiom reports")
    cr = sorted("/" + n + " -text" for n in list(doc["files"]) + [m + ".lean" for m in modules]
                if b"\r" in (FORMAL / n).read_bytes())
    attrs = (FORMAL / ".gitattributes").read_text(encoding="utf-8").splitlines()
    require(attrs[1:] == cr and "/Nineteen.lean -text" in cr, "line-ending exceptions")
    sheet, imports, claims = referee_statements.check_statement(t.PROBLEM)
    names = [c["theorem"] for c in claims]
    require(sheet == SHEET and not sheet.is_symlink() and imports == doc["roots"] and
            names == doc["theorems"], "statement inventory")
    require(set().union(*(routes.reachable(local, n) for n in imports)) == pins.keys(),
            "incomplete proof imports")
    require(sheet.read_bytes() == referee_statements.render(t.PROBLEM, imports, claims).encode("utf-8"),
            "statement bytes")
    program = checks.check_program(imports, claims, doc["negative"])
    controls.validate_sources(imports, claims, program, doc["negative"])
    spec = json.loads((FORMAL / "paths.json").read_bytes())
    require(list(spec["counts"]) == names, "wrong dependency roots")
    return dict(doc=doc, paths=modules, targets=sorted(upstream - {"Init"}), claims=claims, program=program,
                spec=spec, statement=t.digest(sheet), logs=controls.log_plan(pins, doc["tests"]))


def audit(cmd, env, out, data, objects):
    import checks, controls, routes, lean_tools as t
    doc = data["doc"]
    pins = doc["proof"]
    t.check_objects(out, pins, objects)
    full = [*cmd, *t.AUDIT]
    t.reader(cmd, env, out)
    text = t.run([sys.executable, "-E", "-s", "-B", "-X", "utf8", SHARED / "referee_replay.py",
                  FORMAL / "theorem-contracts.json", "--", *full], out, env, out / "referee.log")
    checks.check_referee(text, pins, data["claims"], doc["declarations"])
    print(text, end="", flush=True)
    trace = routes.replay(full, env, out, doc["theorems"], data["spec"])
    controls.reader_controls(doc, data["claims"], text, trace, data["spec"])
    checks.reject(full, env, out, data["program"])
    t.require(data == inputs(), "inputs changed during replay")
    t.check_objects(out, pins, objects)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lean", default="lean", help="Lean executable for the pinned toolchain")
    parser.add_argument("--packages", type=Path, default=FORMAL / ".lake/packages")
    mode = parser.add_mutually_exclusive_group(required=True)
    mode.add_argument("--sources", action="store_true", help="only check source inputs and generated cases")
    mode.add_argument("--cache-modules", action="store_true", help="print direct mathlib cache targets")
    mode.add_argument("--examples", type=Path, help="check board witnesses only in a new folder")
    mode.add_argument("--preflight", action="store_true", help="also verify local toolchain and package pins")
    mode.add_argument("--output", type=Path, help="fresh replay into a new directory outside formal/")
    args = parser.parse_args()
    start = time.monotonic()
    data = inputs()
    if args.cache_modules:
        print(" ".join(data["targets"]))
        return
    print("PASS proof inputs", MAP_HASH, "statement", data["statement"], flush=True)
    print(f"PASS {len(data['paths'])} module sources, {len(data['claims'])} contracts, "
          "alteration and statement regression checks", flush=True)
    if args.sources:
        return
    import lean_tools as t
    import controls
    if args.examples:
        import os
        out = args.examples.resolve()
        t.require(not out.is_relative_to(FORMAL), "output must be outside formal/")
        out.mkdir(exist_ok=False)
        t.require(not any(out.iterdir()), "output directory not empty")
        controls.original_tests(dict(os.environ), out, data["doc"]["tests"])
        t.require(data == inputs(), "inputs changed during example checks")
        return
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
    controls.original_tests(env, out, data["doc"]["tests"])
    objects = {}
    pins = data["doc"]["proof"]
    for i, name in enumerate(pins, 1):
        begin = time.monotonic()
        sha = t.compile_one(name, cmd, env, out, pins, objects, data["doc"]["prints"].get(name, ""))
        print(f"COMPILED {i}/{len(pins)} {name} {sha} {time.monotonic()-begin:.3f}s", flush=True)
    audit(cmd, env, out, data, objects)
    t.require({p.relative_to(out).as_posix() for p in out.rglob("*.log")} == data["logs"], "incomplete log inventory")
    with (out / "verified.json").open("xb") as f:
        f.write(canonical(dict(inputMap=MAP_HASH, statement=data["statement"],
                               driver=t.digest(Path(__file__)), objects=objects)))
    print(f"PASS fresh leaper proof and checks in {time.monotonic()-start:.1f}s", flush=True)


if __name__ == "__main__":
    main()
