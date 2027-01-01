"""Build the four cover modules from source, using the 043 and 048 build ledger."""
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
    require(path.is_file() and path == path.resolve() and digest(path) == expected,
            f"missing, linked or changed file {path.name}")


def imports(path):
    return import_list(path.read_text(encoding="utf-8"), path.name)


def import_list(text, name):
    result = []
    for line in text.splitlines():
        if re.match(r"^\s*(?:(?:public|meta|private)\s+)*import\b", line):
            m = re.fullmatch(r"(?:public )?import ([A-Za-z][\w.]*)\s*", line)
            require(m, f"unrecognized import in {name}: {line}")
            result.append(m[1])
    return result


def upstream(binary, packages, modules):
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
    directly_used = set(sum(sources.values(), [])) - modules.keys()
    for name in sorted(directly_used | {"Lean", "Lean.Environment", "Lean.Replay",
                                       "Lean.Util.FoldConsts", "Lean.PrivateName"}):
        rel = Path(*name.split(".")).with_suffix(".olean")
        found = [lib for lib in paths if (lib / rel).is_file()]
        owner = packages / "mathlib/.lake/build/lib/lean" if name in directly_used else paths[0]
        require(found == [owner], f"missing, misplaced or ambiguous {name}")
    for name in [*modules, "Statement", "PublicationGate", "EarlyImports",
                 "CoverReports", "CoverOwners", "CoverReplay", "Cover2213Client", "Cover2213Check"]:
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
    require(not text, f"{log}: unexpected Lean diagnostics\n{text[-1200:]}")


SOURCE_MAP = digest(FORMAL / "sources.json")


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
    for folder, table in [(FORMAL, "files"), (SHARED, "shared"), (PROBLEM, "checks")]:
        for name, h in doc[table].items():
            pinned(folder / name, h)
    if str(SHARED) not in sys.path:
        sys.path.insert(0, str(SHARED))
    import referee
    import formal_gate
    import referee_statements
    for reader in (referee, formal_gate, referee_statements):
        require(Path(reader.__file__).resolve() == SHARED / (reader.__name__ + ".py"),
                "unexpected referee import")
    modules = referee.module_sources(PROBLEM)
    proof = doc["proof"]
    require(doc["order"] == ["CoverFaces", "JohnsonSquares", "FaceKernels", "FinalCover"] and
            proof.keys() == modules.keys() == set(doc["order"]) == doc["imports"].keys(),
            "incomplete proof inventory")
    generated = doc["generated_imports"]
    require(generated == {"Statement": ["FinalCover"],
                          "EarlyImports": ["Lean", *doc["external"]]}, "client import inventory")
    require(imports(PROBLEM / "Statement.lean") == generated["Statement"], "statement imports")
    names = [*modules, *doc["test_imports"], *generated]
    require(len({name.casefold() for name in names}) == len(names), "module collision")
    require(not any(FORMAL.glob("*.olean*")) and not any(FORMAL.glob("*.ilean")),
            "compiled object among the sources")
    audit = FORMAL / "audit"
    require({path.name for path in audit.iterdir()} ==
            {name + ".lean.in" for name in doc["test_imports"]} | {"expected-axioms.txt"},
            "check inventory differs")
    require(doc["test_imports"] == {
        "CoverOwners": ["Lean.Environment"],
        "CoverReplay": ["Lean.Replay", "Lean.Util.FoldConsts", "Lean.PrivateName"],
        "CoverReports": ["FinalCover"],
        "Cover2213Client": ["FinalCover"],
        "Cover2213Check": ["Lean", "Cover2213Client"],
    }, "wrong reader imports")
    for name, deps in doc["test_imports"].items():
        path = audit / (name + ".lean.in")
        require(imports(path) == deps, f"unexpected check dependencies for {name}")
        require(not referee.source_has_sorry(path.read_text(encoding="utf-8")),
                f"placeholder in {name}")
        if name == "Cover2213Client":
            inspect_source(path.read_text(encoding="utf-8"), name)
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
    require(sorted(external) == doc["external"] and len(external) == 4
            and all(x.startswith("Mathlib.") for x in external), "external import inventory")
    require(reach(doc["imports"], ["FinalCover"]) == seen, "disconnected proof module")
    require(sum(len(set(row) & seen) for row in doc["imports"].values()) == 3, "local edges")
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
               r"reduceBool|reduceNat|initialize|builtin_initialize|skipKernelTC|run_tac|macro|meta)\b"
               r"|#(?:print|check)")
    require(not depth and not re.search(pattern, "".join(code)), f"inspect {name}")


def objects_at(out, digests, modules):
    names = {m + ".olean" for m in modules}
    require(names == digests.keys() == {p.name for p in out.iterdir()}, "unexpected object tree")
    for name, wanted in digests.items():
        pinned(out / name, wanted)


class Build:
    def __init__(self, lean, packages, target):
        self.doc, self.modules = inventory()
        self.cmd, env, self.libs = upstream(lean, packages.resolve(), self.modules)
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
        self.env.update({v: str(out / "tmp") for v in ("TMPDIR", "TEMP", "TMP")})
        store(out / "compiler.json", dict(command=self.cmd, path=self.env["LEAN_PATH"],
                                        source_map=SOURCE_MAP))
        order = self.doc["order"]
        for i, m in enumerate(order, 1):
            start = time.monotonic()
            print("BUILD", i, len(order), m, flush=True)
            path = self.modules[m]
            dest = self.obj / (m + ".olean")
            objects_at(self.obj, self.objects, order[:i-1])
            require(not dest.exists(), f"stale output {m}")
            h = self.doc["proof"][m]
            pinned(path, h)
            deps = {n: self.objects[n + ".olean"] for n in imports(path) if n in self.modules}
            for dep, dep_hash in deps.items():
                pinned(self.obj / (dep + ".olean"), dep_hash)
            call = [*self.cmd, *AUDIT, "--root=" + str(FORMAL), "-o", str(dest), str(path)]
            log = out / "compilation" / (m + ".log")
            clean_lean(m, run(call, FORMAL, self.env, log))
            pinned(path, h)
            result = {dest.name: digest(dest)}
            self.objects.update(result)
            row = dict(module=m, source=h, deps=deps, objects=result, cmd=call,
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
        require(json.loads((self.out / "compiler.json").read_bytes()) ==
                dict(command=self.cmd, path=self.env["LEAN_PATH"], source_map=SOURCE_MAP),
                "changed compiler record")
        objects_at(self.obj, self.objects, self.modules)
        require(json.loads((self.out / "objects.json").read_bytes()) == self.objects, "lost object record")
        ledger = (self.out / "build.jsonl").read_text(encoding="utf-8").splitlines()
        require([json.loads(row) for row in ledger] == self.steps and
                [r["module"] for r in self.steps] == self.doc["order"], "partial compiler record")
        for row in self.steps:
            m = row["module"]
            pinned(self.out / "compilation" / (m + ".log"), row["log"])
