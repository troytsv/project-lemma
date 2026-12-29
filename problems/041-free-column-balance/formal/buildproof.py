"""Compile the free-column proof. The compiler ledger follows Project Lemma 040."""
import time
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
AUDIT = ["-s65536"]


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


HALL = "Mathlib.Combinatorics.Hall.Finite"
HALL_OBJECTS = [
    [
        "b960ec526dece38938b40d93adad3baf82ede6282e1c96b6aa7aa17e8d3e2bbb",
        "5b95989f6525cf8e37123b6836e2cbd77136fcad6fcf1be4014e68a9a5d8d910",
        "e9ad134082fe69f2dab37704a8d53f09fcebca11d2130609c01b4c21cb59d0dc"
    ],
    [
        "4415439be9573db01eb35b7aec2467dab8d8017e90370386e4a7b9945583e3a8",
        "931324e78a321139612cc7696f151d04f93f6a2feabe5ca24ed2589c98957cf7"
    ]
]


def options(out, name, overlay):
    # Normal CLI and hosted replays use Mathlib's own cache. A partially
    # populated offline cache may supply only this exact Hall module.
    if not overlay:
        return []
    require(os.environ.get("GITHUB_ACTIONS") != "true" and set(overlay) == {HALL},
            "supplement outside the offline Hall check")
    for files, hashes in zip(overlay[HALL], HALL_OBJECTS, strict=True):
        for file, expected in zip(files, hashes, strict=True):
            pinned(Path(file), expected)
    path = out / (name + ".json")
    store(path, dict(name=name, importArts=overlay, isModule=False, plugins=[], dynlibs=[], options={}))
    return ["--setup", str(path)]


def upstream(binary, packages, modules, overlay=None):
    # Use only cached upstream objects. No ambient Lean project paths or package updates.
    env = {k: v for k, v in os.environ.items()
           if not k.startswith(("LEAN", "LAKE", "ELAN", "GITHUB")) and k not in ("PYTHONPATH", "PYTHONHOME")}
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
        count = sum((lib / rel).is_file() for lib in paths)
        if overlay and name in overlay:
            require(name == HALL and count == 0 and set(overlay) == {HALL}
                    and os.environ.get("GITHUB_ACTIONS") != "true", f"invalid supplement {name}")
            for files, hashes in zip(overlay[HALL], HALL_OBJECTS, strict=True):
                for file, expected in zip(files, hashes, strict=True):
                    pinned(Path(file), expected)
        else:
            require(count == 1, f"missing or ambiguous {name}")
    for name in modules:
        require(not any((lib / (name + ".olean")).exists() for lib in paths),
                f"project object collides with dependency {name}")
    memory = "-M3550" if os.name == "nt" else "-M6144"
    return [str(lean), "-j1", "-DElab.async=false", memory, "-DwarningAsError=true"], env, libs


def isolated(env, out, libs):
    return dict(env, LEAN_PATH=os.pathsep.join(map(str, [out, *libs])))


def run(cmd, cwd, env, log, expected=0):
    require(not log.exists(), f"occupied log {log.name}")
    reply = subprocess.run(cmd, cwd=cwd, env=env, stdin=subprocess.DEVNULL, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    with log.open("xb") as f:
        f.write(reply.stdout)
    text = reply.stdout.decode("utf-8", "strict").replace("\r\n", "\n")
    require(reply.returncode == expected, f"{log.name} returned {reply.returncode}\n{text[-1400:]}")
    return text


def clean_lean(log, text):
    require(not text.strip(), f"{log}: unexpected Lean diagnostics\n{text[-1200:]}")


SOURCE_MAP = "6a73fe9718b08539cf56f90021883dc1ea340d0bfda88e097c84248f9e7da668"


def store(path, item):
    with path.open("x", encoding="utf-8", newline="\n") as f:
        json.dump(item, f, sort_keys=True, indent=1)
        f.write("\n")


def reach(deps, roots):
    seen, stack = set(), list(roots)
    while stack:
        n = stack.pop()
        if n not in seen:
            seen.add(n)
            stack.extend(x for x in deps[n] if x in deps)
    return seen


def inventory():
    require(__debug__ and sys.version_info >= (3, 11), "Python 3.11+ without -O required")
    pinned(FORMAL / "sources.json", SOURCE_MAP)
    doc = json.loads((FORMAL / "sources.json").read_bytes())
    pinned(ROOT / "LICENSE", doc["license"])
    for folder, table in [(FORMAL, "files"), (SHARED, "shared")]:
        for name, h in doc[table].items():
            pinned(folder / name, h)
    sys.path.insert(0, str(SHARED))
    import referee
    modules = referee.module_sources(PROBLEM)
    proof = doc["proof"]
    require(len(doc["order"]) == len(proof) == 24 and
            proof.keys() == modules.keys() == set(doc["order"]) == doc["imports"].keys()
            == doc["declarations"].keys(), "incomplete proof inventory")
    require(sum(doc["declarations"].values()) == 328, "declaration count")
    seen, external = set(), set()
    for m in doc["order"]:
        src = modules[m]
        require(src == FORMAL / (m + ".lean"), f"misplaced module {m}")
        pinned(src, proof[m])
        body = src.read_text(encoding="utf-8")
        require(not referee.source_has_sorry(body), f"placeholder in {m}")
        inspect_source(body, m)
        deps = imports(src)
        require(deps == doc["imports"][m], f"imports changed for {m}")
        require(set(deps) & modules.keys() <= seen, f"out of order {m}")
        seen.add(m)
        external.update(set(deps) - modules.keys())
    require(sorted(external) == doc["external"] and len(external) == 10
            and all(x.startswith("Mathlib.") for x in external), "external import inventory")
    require(reach(doc["imports"], ["Paper041"]) == seen, "disconnected proof module")
    require(sum(len(set(row) & seen) for row in doc["imports"].values()) == 26, "local edges")
    return doc, modules


def inspect_source(body, name):
    # Scan a line at a time after removing nested explanatory comments.
    depth = 0
    code = []
    for line in body.splitlines():
        i = 0
        while i < len(line):
            if not depth and line.startswith("--", i):
                break
            if line.startswith("/-", i):
                depth += 1
                i += 2
            elif depth and line.startswith("-/", i):
                depth -= 1
                i += 2
            else:
                if not depth:
                    code.append(line[i])
                i += 1
        code.append("\n")
    pattern = (r"\b(?:axiom|unsafe|admit|sorry|sorryAx|native_decide|implemented_by|extern|"
               r"partial|run_cmd|ofReduceBool|ofReduceNat|eval|opaque|elab|unsafeCast|trustCompiler|"
               r"reduceBool|reduceNat|initialize|builtin_initialize)\b|#(?:print|check)")
    require(not depth and not re.search(pattern, "".join(code)), f"inspect {name}")


def objects_at(out, digests, modules):
    names = {m + ".olean" for m in modules}
    require(names == digests.keys() == {p.name for p in out.iterdir()}, "unexpected object tree")
    for name, wanted in digests.items():
        pinned(out / name, wanted)


class Build:
    def __init__(self, lean, packages, target, overlay=None):
        self.overlay = overlay
        self.doc, self.modules = inventory()
        self.cmd, env, self.libs = upstream(lean, packages.resolve(), self.modules, overlay)
        self.out = target.resolve()
        self.obj = self.out / "objects"
        self.env = isolated(env, self.obj, self.libs)
        require(not any(os.pathsep in str(p) for p in [self.out, *self.libs]), "path-list separator in path")
        require(not self.out.is_relative_to(PROBLEM) and not self.out.is_relative_to(packages.resolve()),
                "choose new output outside the problem and the library cache")
        self.objects = {}
        self.steps = []
        self.start = time.monotonic()

    def build(self):
        out = self.out
        out.mkdir(parents=True, exist_ok=False)
        for name in ("objects", "compilation", "tmp"):
            (out / name).mkdir()
        if self.overlay:
            (out / "setup").mkdir()
        self.env.update({v: str(out / "tmp") for v in ("TMPDIR", "TEMP", "TMP")})
        store(out / "compiler.json", dict(command=self.cmd, path=self.env["LEAN_PATH"],
                                        source_map=SOURCE_MAP, supplement=sorted(self.overlay or {})))
        order = self.doc["order"]
        for i, m in enumerate(order, 1):
            start = time.monotonic()
            print("BUILD", i, len(order), m, flush=True)
            path = self.modules[m]
            dest = self.obj / (m + ".olean")
            require(not dest.exists(), f"stale output {m}")
            h = self.doc["proof"][m]
            pinned(path, h)
            deps = {n: self.objects[n + ".olean"] for n in imports(path) if n in self.modules}
            for dep, dep_hash in deps.items():
                pinned(self.obj / (dep + ".olean"), dep_hash)
            extra = []
            if self.overlay and "FBHall" in reach(self.doc["imports"], [m]):
                extra = options(out / "setup", m, self.overlay)
            call = [*self.cmd, *AUDIT, "--root=" + str(FORMAL), *extra, "-o", str(dest), str(path)]
            log = out / "compilation" / (m + ".log")
            clean_lean(m, run(call, FORMAL, self.env, log))
            pinned(path, h)
            result = {dest.name: digest(dest)}
            self.objects.update(result)
            row = dict(module=m, source=h, deps=deps, objects=result, cmd=call,
                       setup=digest(Path(extra[1])) if extra else None,
                       log=digest(log), elapsed=round(time.monotonic() - start, 3))
            self.steps.append(row)
            with (out / "build.jsonl").open("a", encoding="utf-8", newline="\n") as fp:
                print(json.dumps(row, sort_keys=True), file=fp)
        objects_at(self.obj, self.objects, order)
        store(out / "objects.json", self.objects)
        print("COMPILED", len(order), "modules,", len(self.objects), "artifacts,",
              round(time.monotonic() - self.start, 2), "seconds", flush=True)

    def recheck(self):
        require(inventory() == (self.doc, self.modules), "sources drifted")
        objects_at(self.obj, self.objects, self.modules)
        require(json.loads((self.out / "objects.json").read_bytes()) == self.objects, "lost object record")
        ledger = (self.out / "build.jsonl").read_text(encoding="utf-8").splitlines()
        require([json.loads(row) for row in ledger] == self.steps and
                [r["module"] for r in self.steps] == self.doc["order"], "partial compiler record")
        for row in self.steps:
            m = row["module"]
            pinned(self.out / "compilation" / (m + ".log"), row["log"])
            if row["setup"]:
                pinned(self.out / "setup" / (m + ".json"), row["setup"])
