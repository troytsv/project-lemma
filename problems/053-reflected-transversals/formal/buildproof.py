"""Compile Paper 053 in an empty tree, including the dependency closure from Paper 042."""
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


# The offline Windows rig has an incomplete official cache. These are the only
# three substitutes allowed locally. A public replay uses the upstream cache.
SUPPLEMENTS = {
    "Mathlib.Algebra.Order.Star.Real": [
        [
            "bafcaee29b03ac9e9972b265a5a40719a85593f8e450c89787a15da921b5d86c",
            "2eb09f5bb5578b3feaf879ba4e1251dfbdbdc93813f2b09394ed4d8480780965",
            "bdc8c943cbaa86925788bacea9b2d60203b79b804c0ccdc67d186f5dea4e0c8d"
        ],
        [
            "399c1551b880d45d9eee7fc267c514eb791bcefd1856cf764fbb050c906251ee",
            "f6cbdd545891748c739d4e053313daf3e1a1c7197e50d554694d603599a1c1d1"
        ]
    ],
    "Mathlib.Basic.NNReal.Star": [
        [
            "bcbdd85b21a3dcb4c00779778e9c5703c30f0027989eece76e71d91c4018a28b",
            "98ed522c33f594585ab1d26a9fa51bfdc14a9246d433c8760af1252a96534da8",
            "2fe4d3198ff95cb205db822d2c6980957bbe7a161dce91a9439dce87d7fb0ee8"
        ],
        [
            "c488a3cb9b8e1659754a990af7bb70de6302c7ed1f6aa6b8498ab9993f765e99",
            "a13eacc93255ef53fc9bd3cc422d7810fead1ae43f67d9060573899b1e6424be"
        ]
    ],
    "Mathlib.Combinatorics.SimpleGraph.Metric": [
        [
            "1e33b9e58705977b7d9d8d7062f2aa9860b5496172e74457a89c333efbc43ebe",
            "21a7aa22306aaaedbc0f44129778bb61d91bcbf45a423c470522f5f2a6c85943",
            "d9628750eb9a51a1f564159597e88b48c31587b4a8897edc3d91690a338107e5"
        ],
        [
            "0e1a98176059eda452786fdc5a159ef9dc49434f4d3bb517b0ad15138e21f5fb",
            "f59f8e1c9c82ebd51314149d27a331b7ef84f54ffbe4feeef595a77289b272c8"
        ]
    ]
}
PARTS = (".olean", ".olean.server", ".olean.private", ".ir.sig", ".ir")


def module_path(m, suffix):
    return Path(*m.split(".")).with_suffix(suffix).as_posix()


def verify_supplements(overlay):
    require(os.environ.get("GITHUB_ACTIONS") != "true"
            and set(overlay) == set(SUPPLEMENTS), "wrong local overlay")
    for key, rows in overlay.items():
        for files, hashes in zip(rows, SUPPLEMENTS[key], strict=True):
            for f, h in zip(files, hashes, strict=True):
                pinned(Path(f), h)


def options(out, name, overlay):
    if not overlay:
        return []
    verify_supplements(overlay)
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
    direct = set(sum(sources.values(), [])) - modules.keys()
    if overlay:
        verify_supplements(overlay)
    for name in sorted(direct | SUPPLEMENTS.keys()):
        rel = Path(*name.split(".")).with_suffix(".olean")
        count = sum((lib / rel).is_file() for lib in paths)
        if overlay and name in overlay:
            require(count == 0, f"supplement would shadow {name}")
        else:
            require(count == 1, f"missing or ambiguous {name}")
    for name in modules:
        require(not any((lib / module_path(name, ".olean")).exists() for lib in paths),
                f"project object collides with dependency {name}")
    memory = "-M3100" if os.name == "nt" else "-M6144"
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


SOURCE_MAP = "97176ca17137e810d57b6eedcb0230d3884c2bae0e11467dbc58a4ae0bc805a3"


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
    require(len(doc["order"]) == len(proof) == 88 and
            proof.keys() == modules.keys() == set(doc["order"]) == doc["imports"].keys()
            == doc["declarations"].keys(), "incomplete proof inventory")
    require(len(doc["added"]) == 9 and doc["order"][-9:] == doc["added"], "new sources")
    require(sum(doc["declarations"][m] for m in proof if m not in doc["added"]) == 688, "declaration count")
    seen, external = set(), set()
    for m in doc["order"]:
        src = modules[m]
        require(src == FORMAL / module_path(m, ".lean"), f"misplaced module {m}")
        pinned(src, proof[m])
        body = src.read_text(encoding="utf-8")
        require(not referee.source_has_sorry(body), f"placeholder in {m}")
        inspect_source(body, m)
        deps = imports(src)
        require(deps == doc["imports"][m], f"imports changed for {m}")
        require(set(deps) & modules.keys() <= seen, f"out of order {m}")
        seen.add(m)
        external.update(set(deps) - modules.keys())
    require(sorted(external) == doc["external"] and len(external) == 19
            and all(x.startswith("Mathlib.") for x in external), "external import inventory")
    require(reach(doc["imports"], ["Paper053"]) == seen, "disconnected proof module")
    require(sum(len(set(row) & seen) for row in doc["imports"].values()) == doc["edges"], "local edges")
    flags = sorted(m for m, path in modules.items() if "module" in path.read_text(encoding="utf-8").splitlines())
    require(flags == doc["split"] and len(flags) == 5, "private object inventory")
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
    names = {module_path(m, s) for m in modules for s in (PARTS if "." in m else [".olean"])}
    require(names == digests.keys() == {p.relative_to(out).as_posix() for p in out.rglob("*") if p.is_file()},
            "unexpected object tree")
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
            dest = self.obj / module_path(m, ".olean")
            dest.parent.mkdir(exist_ok=True, parents=True)
            require(not dest.exists(), f"stale output {m}")
            h = self.doc["proof"][m]
            pinned(path, h)
            deps = {}
            for n in imports(path):
                if n in self.modules:
                    for ext in PARTS if n in self.doc["split"] else [".olean"]:
                        key = module_path(n, ext)
                        deps[key] = self.objects[key]
                        pinned(self.obj / key, deps[key])
            extra = options(out / "setup", m, self.overlay)
            call = [*self.cmd, *AUDIT, "--root=" + str(FORMAL), *extra, "-o", str(dest), str(path)]
            log = out / "compilation" / (m + ".log")
            clean_lean(m, run(call, FORMAL, self.env, log))
            pinned(path, h)
            result = {module_path(m, ext): digest(self.obj / module_path(m, ext))
                      for ext in (PARTS if m in self.doc["split"] else [".olean"])}
            require(result.keys().isdisjoint(self.objects), f"object overwritten {m}")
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
