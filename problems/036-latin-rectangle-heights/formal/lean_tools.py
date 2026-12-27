"""Compiler, library pins and object-level invariants for the Latin rectangle replay."""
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
SIDECARS = {"FiniteHall" + s for s in (".ir", ".ir.sig", ".olean.private", ".olean.server")}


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
           if not k.startswith(("LEAN_", "LAKE_", "ELAN_")) and k not in ("PYTHONPATH", "PYTHONHOME")}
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
    for name in sorted(set(sum(sources.values(), [])) - modules.keys()):
        rel = Path(*name.split(".")).with_suffix(".olean")
        require(sum((lib / rel).is_file() for lib in paths) == 1, f"missing or ambiguous {name}")
    for name in modules:
        require(not any((lib / (name + ".olean")).exists() for lib in paths),
                f"project object collides with dependency {name}")
    # The vendored module retains its original Windows bytes. Upstream checkouts
    # can use either newline convention at the pinned revision.
    original = packages / "mathlib/Mathlib/Combinatorics/Hall/Finite.lean"
    require(original.read_text(encoding="utf-8") == modules["FiniteHall"].read_text(encoding="utf-8"),
            "Hall source differs from mathlib")
    memory = "-M3550" if os.name == "nt" else "-M6144"
    return [str(lean), "-j1", "-DElab.async=false", memory, "-DwarningAsError=true"], env, libs


def isolated(env, out, libs):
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


def compile_one(name, cmd, env, out, pins, objects):
    path = FORMAL / (name + ".lean")
    dest = out / (name + ".olean")
    require(not dest.exists(), f"pre-existing object {dest.name}")
    pinned(path, pins[name])
    for dep in imports(path):
        if dep in pins:
            require(dep in objects, f"{name} needs earlier {dep}")
            pinned(out / (dep + ".olean"), objects[dep])
    if "FiniteHall" in objects:
        for key in SIDECARS:
            pinned(out / key, objects[key])
    log = run([*cmd, "-o", dest, path.name], FORMAL, env, out / (name + ".log"))
    clean_lean(name, log)
    pinned(path, pins[name])
    if name == "FiniteHall":
        for key in SIDECARS:
            objects[key] = digest(out / key)
    objects[name] = digest(dest)
    return objects[name]


def check_objects(out, pins, objects):
    require(set(objects) == set(pins) | SIDECARS, "incomplete object inventory")
    expected = {k + ".olean" for k in pins} | SIDECARS
    actual = {p.relative_to(out).as_posix() for p in out.rglob("*")
              if p.is_file() and (".olean" in p.suffixes or ".ir" in p.suffixes)}
    require(expected == actual, f"object directory mismatch {sorted(expected ^ actual)}")
    for key, sha in objects.items():
        pinned(out / (key if key in SIDECARS else key + ".olean"), sha)


def reader(cmd, env, out):
    statement = PROBLEM / "Statement.lean"
    text = run([*cmd, *AUDIT, statement], out, env, out / "statement.log")
    clean_lean("standalone statement sheet", text)
    print("PASS standalone Statement.lean", digest(statement), flush=True)
