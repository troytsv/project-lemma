"""Check inputs, rebuild the three- and four-shift proofs, then audit the resulting declarations."""
import argparse
from hashlib import sha256
import json
import os
from pathlib import Path
import re
import sys
import time

MAP_HASH = "353219960400bd513d60cfa7ab8d730dcfa8718a336fbd80d07bf04c28ba5c73"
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
    actual = set()
    for parent, dirs, files in os.walk(FORMAL):
        if Path(parent) == FORMAL:
            dirs[:] = [d for d in dirs if d not in {".lake", "__pycache__"}]
        for name in dirs:
            if (Path(parent) / name).is_symlink():
                raise ValueError(f"linked formal directory {name}")
        actual.update((Path(parent) / name).relative_to(FORMAL).as_posix() for name in files)
    expected = {name + ".lean" for name in doc["proof"]} | doc["files"].keys() | {"proof-map.json", "replay.py"}
    if actual != expected:
        raise ValueError(f"untracked or missing formal files: {sorted(actual ^ expected)}")
    return doc


def canonical(data):
    return (json.dumps(data, ensure_ascii=False, indent=2) + "\n").encode("utf-8")


def inputs():
    if not __debug__ or sys.version_info < (3, 10):
        raise ValueError("use Python 3.10 or later without -O")
    doc = load_map()
    import checks, probes, referee, referee_statements as sheets, lean_tools as t
    from lean_tools import require
    pins = doc["proof"]
    modules = referee.module_sources(t.PROBLEM)
    require(len(modules) == 95 and modules.keys() == pins.keys() == doc["declarations"].keys()
            and sum(doc["declarations"].values()) == 1425, "module inventory")
    require(sheets.ROOT == ROOT == t.ROOT and len({k.lower() for k in pins}) == len(pins), "package layout")
    local, external, needs = {}, set(), set()
    bad = r"\b(sorry|admit|axiom|unsafe|native_decide|implemented_by|extern|run_cmd|opaque)\b|#(eval|check|print)"
    for name in pins:
        path = modules[name]
        require(path == FORMAL / (name + ".lean"), f"misplaced module {name}")
        source = path.read_text(encoding="utf-8")
        require(not re.search(bad, source) and "module" not in source.splitlines(), f"inspect {name}")
        deps = t.imports(path)
        require(len(deps) == len(set(deps)) and set(deps) & pins.keys() <= local.keys(), ("imports", name))
        local[name] = sorted(set(deps) & pins.keys())
        if t.HALL in deps or needs.intersection(deps):
            needs.add(name)
        external |= set(deps) - pins.keys()
    require(len(external) == 16 and all(x.startswith("Mathlib.") for x in external), "upstream imports")
    require(needs == {"AbelianPacking", "AbelianClaims"}, ("Hall consumers", needs))
    cr = sorted("/" + n + " -text" for n in list(doc["files"]) + [m + ".lean" for m in modules]
                if b"\r" in (FORMAL / n).read_bytes())
    attrs = (FORMAL / ".gitattributes").read_text(encoding="utf-8").splitlines()
    require(attrs == ["* text eol=lf", *cr] and "/FourLiteral.lean -text" in cr, "line-ending exceptions")
    sheet, imports, claims = sheets.check_statement(t.PROBLEM)
    require(sheet == SHEET and not sheet.is_symlink() and len(claims) == 67 and len(imports) == 17,
            "statement inventory")
    require(sheet.read_bytes() == sheets.render(t.PROBLEM, imports, claims).encode("utf-8"), "statement bytes")
    require(set().union(*(checks.reach(local, m) for m in imports)) == pins.keys(), "unreachable source")
    targets, programs, failures, extra = probes.plans(imports, claims, doc["checks"])
    require(len(programs) == 41 and len(doc["boards"]) == 10, "probe or physical inventory")
    hall_probes = {label.replace("/", "-") for label, code in programs.items()
                   if not needs.isdisjoint(re.findall(r"(?m)^import (\S+)", code.decode("utf-8")))}
    require({"triple-Alterations", "combined-Alterations"} <= hall_probes, "shared setup filenames")
    require(len(hall_probes) == len({p.casefold() for p in hall_probes}), "colliding setup filenames")
    checks.detect_counterfeits()
    return dict(doc=doc, paths=modules, upstream=sorted(external), uses_hall=needs, claims=claims,
                targets=targets, programs=programs, failures=failures, extra=extra,
                statement=t.digest(sheet), driver=t.digest(Path(__file__)))


def first_import(cmd, env, out, mathlib, data):
    import lean_tools as t
    (out / "setup").mkdir()
    hall = t.build_hall(cmd, env, out / "hall", mathlib)
    # Load the union of the external dependencies upfront with the actual stack and memory settings.
    src = out / "Upstream.lean"
    with src.open("xb") as f:
        f.write(("import Lean\n" + "".join(f"import {m}\n" for m in data["upstream"])).encode())
    job = t.setup(cmd, out, hall, "Upstream")
    report = t.run([*job, *t.AUDIT, src.name], out, env, out / "imports.log")
    t.clean_lean("all upstream imports", report)
    t.check_hall_objects(out / "hall", hall)
    print("PASS fresh Hall and all direct upstream imports with Lean", flush=True)
    return hall


def referee(cmd, env, out, hall, data):
    import checks, lean_tools as t
    t.reader(t.setup(cmd, out, hall, "Statement"), env, out)
    full = [*t.setup(cmd, out, hall, "PublicationGate"), *t.AUDIT]
    text = t.run([sys.executable, "-E", "-s", "-B", "-X", "utf8", SHARED / "referee_replay.py",
                  FORMAL / "theorem-contracts.json", "--", *full], out, env, out / "referee.log")
    doc = data["doc"]
    args = (doc["proof"], data["claims"], doc["declarations"])
    checks.check_referee(text, *args)
    first = text.splitlines(keepends=True)[0]
    checks.expect_failure(checks.check_referee, first + text, *args)
    checks.expect_failure(checks.check_referee, text.replace(first, "", 1), *args)
    checks.expect_failure(checks.check_referee, text.replace("REFEREE_MODULE ", "REFEREE_MODULE stray ", 1), *args)
    print(text, end="", flush=True)


def audit(cmd, env, out, hall, data):
    import checks, probes, lean_tools as t
    doc = data["doc"]
    results = {}
    for label, code in data["programs"].items():
        key, name = label.split("/")
        dest = out / "checks" / key
        dest.mkdir(parents=True, exist_ok=True)
        src = dest / (name + ".lean")
        with src.open("xb") as f:
            f.write(code)
        with_hall = not data["uses_hall"].isdisjoint(t.imports(src))
        job = t.setup(cmd, out, hall, name, key) if with_hall else cmd
        audit_flags = ["-DmaxHeartbeats=1100000", *t.AUDIT[1:]] if key in probes.AUX else t.AUDIT
        report = t.run([*job, *audit_flags, src.name], dest, env, dest / (name + ".log"),
                       expected=int(label in data["failures"]))
        t.require(src.read_bytes() == code, f"changed probe {label}")
        info = (doc["checks"][key]["programs"][name] if key != "combined" else {"values": data["extra"]})
        graph = probes.evaluate(label, report, info, data["failures"])
        if graph:
            t.require(key not in results, label)
            results[key] = graph
        print("PASS", label, len(data["failures"].get(label, ())) or "", flush=True)
    t.require(results.keys() == doc["checks"].keys(), "missing component graph")
    unique = checks.coverage(results, data["targets"], doc["declarations"])
    t.require(unique == 1423, "distinct declaration count")
    print("PASS nine dependency graphs, 1425 entries, 1423 distinct names", flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__, allow_abbrev=False)
    parser.add_argument("--lean", default="lean", help="Lean executable for the pinned toolchain")
    parser.add_argument("--packages", type=Path, default=FORMAL / ".lake/packages")
    mode = parser.add_mutually_exclusive_group(required=True)
    mode.add_argument("--sources", action="store_true", help="check source inputs and generated tests only")
    mode.add_argument("--cache-modules", action="store_true", help="print mathlib cache targets")
    mode.add_argument("--preflight", action="store_true", help="also verify local toolchain and package pins")
    mode.add_argument("--imports", type=Path, help="rebuild Hall and check all upstream imports in a fresh directory")
    mode.add_argument("--output", type=Path, help="full clean proof and verification in a fresh directory")
    args = parser.parse_args()
    switches = [part.split("=",1)[0] for part in sys.argv[1:] if part.startswith("--")]
    if len(set(switches)) != len(switches):
        parser.error("repeated option")
    start = time.monotonic()
    data = inputs()
    if args.cache_modules:
        # The Hall module itself is built in isolation from its pinned upstream source.
        import lean_tools as t
        print(" ".join(sorted(set(data["upstream"]) - {t.HALL} | t.HALL_DEPS)))
        return
    print("PASS proof inputs", MAP_HASH, "statement", data["statement"], flush=True)
    print("PASS 95 modules, 67 linked and 44 auxiliary contracts, generated tests and diagnostics", flush=True)
    if args.sources:
        return
    import lean_tools as t
    binary = str(Path(args.lean).resolve()) if Path(args.lean).is_file() else args.lean
    packages = args.packages.resolve()
    cmd, env, libs = t.upstream(binary, packages, data["paths"])
    print("PASS toolchain and nine upstream pins", flush=True)
    if args.preflight:
        return
    out = (args.output or args.imports).resolve()
    t.require(not out.is_relative_to(FORMAL) and not out.is_relative_to(packages), "choose a separate directory")
    out.mkdir(exist_ok=False)
    t.require(not any(out.iterdir()), "output directory not empty")
    mathlib = packages / "mathlib"
    obj = out / "objects"
    obj.mkdir()
    env = t.isolated(env, obj, libs)
    hall = first_import(cmd, env, out, mathlib, data)
    if args.imports:
        return
    objects = {}
    pins = data["doc"]["proof"]
    for i, name in enumerate(pins, 1):
        begin = time.monotonic()
        job = t.setup(cmd, out, hall, name) if name in data["uses_hall"] else cmd
        sha = t.compile_one(name, job, env, obj, pins, objects, data["paths"][name])
        print(f"COMPILED {i}/{len(pins)} {name} {sha} {time.monotonic()-begin:.3f}s", flush=True)
    t.check_objects(obj, pins, objects)
    referee(cmd, env, out, hall, data)
    audit(cmd, env, out, hall, data)
    import boards
    boards.run(out, env, data["doc"]["boards"])
    t.check_hall_objects(out / "hall", hall)
    for group in ("triple", "combined"):
        setup = json.loads((out / "setup" / (group + "-Alterations.json")).read_bytes())
        t.require(setup["name"] == "Alterations" and list(setup["importArts"]) == [t.HALL],
                  "lost or stale setup")
    t.check_hall(mathlib)
    t.check_objects(obj, pins, objects)
    t.require(data == inputs(), "changed inputs")
    logs = {"hall.log", "imports.log", "statement.log", "referee.log"}
    logs.update(f"objects/mod-{m}.log" for m in pins)
    logs.update("checks/" + m + ".log" for m in data["programs"])
    logs.update("boards/" + k + ".log" for k in data["doc"]["boards"])
    hashes = {p.relative_to(out).as_posix(): t.digest(p) for p in out.rglob("*.log")}
    t.require(logs == hashes.keys(), "incomplete log coverage")
    with (out / "verified.json").open("xb") as f:
        f.write(canonical(dict(inputs=MAP_HASH, statement=data["statement"], driver=data["driver"],
                               objects=objects, hall=hall, logs=hashes)))
    print(f"PASS fresh three- and four-shift replay in {time.monotonic()-start:.1f}s", flush=True)


if __name__ == "__main__":
    main()
