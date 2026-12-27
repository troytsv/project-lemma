"""Compiler, library pins and object-level invariants for the prescribed-shift replay."""
from hashlib import sha256
import json
import os
from pathlib import Path
import re
import subprocess
import sys

FORMAL = Path(__file__).resolve().parent
PROBLEM = FORMAL.parent
ROOT = PROBLEM.parents[1]
SHARED = ROOT / "tools/skills/project-lemma-publication/scripts"
TOOLCHAIN = "611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9"
AUDIT = ["-DmaxHeartbeats=1000000", "-DmaxRecDepth=18000", "-s32768"]
PARTS = (".olean",)
HALL = "Mathlib.Combinatorics.Hall.Finite"
HALL_SOURCE = "6d04d6f81cfc4fb1e7c8ecc4889eca396f7b534f90dbc52f6ca6a68c6e7fc341"
HALL_DEPS = {"Mathlib.Data.Fintype.Powerset", "Mathlib.Data.Set.Finite.Basic"}
ARTS = ((".olean", ".olean.server", ".olean.private"), (".ir.sig", ".ir"))


def require(value, reason):
    if not value:
        raise ValueError(reason)


def digest(path):
    return sha256(path.read_bytes()).hexdigest()


def text_digest(text):
    return sha256(text.replace("\r\n", "\n").encode("utf-8")).hexdigest()


def pinned(path, expected):
    require(path.is_file() and not path.is_symlink() and digest(path) == expected,
            f"missing, linked or changed file {path.name}")


def imports(path):
    lines = path.read_text(encoding="utf-8").splitlines()
    result = []
    for line in lines:
        if re.match(r"^\s*(?:(?:public|meta|private)\s+)*import\b", line):
            m = re.fullmatch(r"(?:public )?import ([A-Za-z][\w.]*)\s*", line)
            require(m, f"unrecognized import in {path.name}: {line}")
            result.append(m[1])
    return result


def upstream(binary, packages, modules):
    # Use only cached upstream objects. No ambient Lean project paths or package updates.
    env = {k: v for k, v in os.environ.items()
           if not k.upper().startswith(("LEAN_", "LAKE_", "ELAN_")) and k not in ("PYTHONPATH", "PYTHONHOME")}
    env.update(LEAN_NUM_THREADS="1", PYTHONDONTWRITEBYTECODE="1", PYTHONUTF8="1")
    def query(*args):
        return subprocess.check_output(args, cwd=FORMAL, env=env, encoding="utf-8").strip()
    prefix = Path(query(binary, "--print-prefix")).resolve()
    lean = prefix / "bin" / ("lean.exe" if os.name == "nt" else "lean")
    version = query(lean, "--version")
    require("version 4.36.0," in version and query(lean, "--githash") == TOOLCHAIN, version)
    print(version, flush=True)
    deps = json.loads((FORMAL / "lake-manifest.json").read_bytes())["packages"]
    require(len(deps) == len({p["name"] for p in deps}) == 9, "expected nine package revisions")
    libs = []
    for p in sorted(deps, key=lambda d: d["name"]):
        name = p["name"]
        checkout = packages / name
        # A pinned Lake checkout is detached. Reject an ambiguous or moving ref.
        rev = (checkout / ".git/HEAD").read_text(encoding="ascii").strip()
        require(rev == p["rev"], f"{name}: expected detached {p['rev']}, got {rev}")
        print("Upstream", name, rev)
        lib = checkout / ".lake/build/lib/lean"
        if lib.is_dir():
            libs.append(lib)
        else:
            require(name == "Cli", f"no library objects for {name}")
    sources = {name: imports(path) for name, path in modules.items()}
    paths = [prefix / "lib/lean", *libs]
    require(all(os.pathsep not in str(path) for path in paths), "reserved search-path separator")
    # The import audit also loads Lean directly. A stale package copy of
    # either root must not shadow the toolchain.
    direct = set(sum(sources.values(), [])) - modules.keys()
    require(HALL in direct, "missing Hall edge")
    check_hall(packages / "mathlib")
    for name in sorted((direct - {HALL}) | HALL_DEPS | {"Lean", "Init"}):
        rel = Path(*name.split(".")).with_suffix(".olean")
        require(sum((lib / rel).is_file() for lib in paths) == 1, f"missing or ambiguous {name}")
    for name in modules:
        require(not any((lib / (name + ".olean")).exists() for lib in paths),
                f"project object collides with dependency {name}")
    memory = "-M3550" if os.name == "nt" else "-M6144"
    return [str(lean), "-j1", "-DElab.async=false", memory, "-DwarningAsError=true"], env, libs


def isolated(env, out, libs):
    require(os.pathsep not in str(out), "reserved search-path separator")
    return dict(env, LEAN_PATH=os.pathsep.join(map(str, [out, *libs])))


def run(cmd, cwd, env, log, expected=0):
    require(not log.exists(), f"occupied log {log.name}")
    reply = subprocess.run(cmd, cwd=cwd, env=env, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    with log.open("xb") as f:
        f.write(reply.stdout)
    text = reply.stdout.decode("utf-8", "strict").replace("\r\n", "\n")
    require(reply.returncode == expected, f"{log.name} returned {reply.returncode}\n{text[-1400:]}")
    return text


def clean_lean(log, text):
    require(not text.strip(), f"{log}: unexpected Lean diagnostics\n{text[-1200:]}")


def compile_one(name, cmd, env, out, pins, objects, path):
    dest = out / (name + ".olean")
    require(not dest.exists(), f"pre-existing object {dest.name}")
    pinned(path, pins[name])
    for dep in imports(path):
        if dep in pins:
            for s in PARTS:
                key = dep + s
                require(key in objects, f"{name} needs earlier {dep}")
                pinned(out / key, objects[key])
    log = run([*cmd, "-o", dest, path.name], path.parent, env, out / ("mod-" + name + ".log"))
    clean_lean(name, log)
    pinned(path, pins[name])
    for s in PARTS:
        key = name + s
        artifact = out / key
        require(artifact.is_file() and not artifact.is_symlink() and artifact.stat().st_size, key)
        objects[key] = digest(artifact)
    return objects[name + ".olean"]


def check_objects(out, pins, objects):
    expected = {name + s for name in pins for s in PARTS}
    require(expected == objects.keys(), "incomplete object inventory")
    actual = {p.relative_to(out).as_posix() for p in out.rglob("*")
              if p.is_file() and (".olean" in p.suffixes or ".ir" in p.suffixes)}
    require(expected == actual, f"object directory mismatch {sorted(expected ^ actual)}")
    for key, sha in objects.items():
        pinned(out / key, sha)


def reader(cmd, env, out):
    statement = PROBLEM / "Statement.lean"
    text = run([*cmd, *AUDIT, statement], out, env, out / "statement.log")
    clean_lean("standalone statement sheet", text)
    print("PASS standalone Statement.lean", digest(statement), flush=True)


def check_hall(mathlib):
    path = mathlib / "Mathlib/Combinatorics/Hall/Finite.lean"
    require(not path.is_symlink() and text_digest(path.read_text(encoding="utf-8")) == HALL_SOURCE,
            "Hall source differs from the pinned mathlib input")
    require(set(imports(path)) == HALL_DEPS, "Hall imports changed")
    return path


def build_hall(cmd, env, directory, mathlib):
    # Keep the upstream module name. No writes to the package or the project library.
    src = check_hall(mathlib)
    directory.mkdir()
    log = run([*cmd, "--root=" + str(mathlib), "-o", directory / "Finite.olean", src],
              directory.parent, env, directory.parent / "hall.log")
    clean_lean(HALL, log)
    check_hall(mathlib)
    pins = {"Finite" + suffix: digest(directory / ("Finite" + suffix))
            for group in ARTS for suffix in group}
    check_hall_objects(directory, pins)
    return pins


def check_hall_objects(directory, pins):
    names = {"Finite" + s for group in ARTS for s in group}
    require({p.name for p in directory.iterdir()} == names == pins.keys(), "Hall artifact inventory")
    for key, pin in pins.items():
        pinned(directory / key, pin)
        require((directory / key).stat().st_size > 0, "empty Hall artifact")


def setup(cmd, out, pins, name, group=""):
    # Inject just this module. This also works with a partial upstream cache.
    here = out / "hall"
    check_hall_objects(here, pins)
    files = [[str(here / ("Finite" + s)) for s in group] for group in ARTS]
    # Distinct probes may have the same Lean filename, e.g. two Alterations.lean scripts.
    stem = group + "-" + name if group else name
    path = out / "setup" / (stem + ".json")
    data = {"name": name, "isModule": False, "importArts": {HALL: files},
            "plugins": [], "dynlibs": [], "options": {}}
    with path.open("xb") as f:
        f.write(json.dumps(data, ensure_ascii=False).encode("utf-8"))
    return [*cmd, "--setup=" + str(path)]
