"""Import probe and hosted referee metadata."""
import os
from pathlib import Path
import re

from buildproof import require


def referee_context(env):
    """Forward revision metadata only to the shared referee on Actions."""
    if os.environ.get("GITHUB_ACTIONS") != "true":
        return env, None
    revision = os.environ.get("GITHUB_SHA", "")
    folder = Path(os.environ.get("RUNNER_TEMP", ""))
    require(re.fullmatch("[0-9a-f]{40}", revision), "invalid GITHUB_SHA")
    require(folder.is_absolute() and folder.is_dir(), "need an absolute RUNNER_TEMP")
    path = folder / "referee-audit.txt"
    require(not path.is_symlink() and not path.exists(), "stale referee audit")
    context = dict(env, GITHUB_ACTIONS="true", GITHUB_SHA=revision, RUNNER_TEMP=str(folder))
    return context, (revision, path)


def compare_receipt(target, text):
    """The referee records the module and statement passes after the direct type checks."""
    if target is None:
        return
    revision, path = target
    rows = text.splitlines()
    start, = [i for i, row in enumerate(rows) if row.startswith("REFEREE_REVISION ")]
    require(rows[start] == "REFEREE_REVISION " + revision, "wrong referee revision")
    require(path.is_file() and not path.is_symlink() and
            path.read_text(encoding="utf-8") == "\n".join(rows[start:]) + "\n", "wrong referee audit")


def early(t, modules, path, lean, packages):
    cmd, env, libs = t.upstream(lean, packages, modules)
    path.mkdir(parents=True, exist_ok=False)
    obj = path / "objects"
    obj.mkdir()
    isolated = t.isolated(env, obj, libs)
    isolated.update({k: str(path) for k in ("TMPDIR", "TMP", "TEMP")})
    targets = sorted({d for f in modules.values() for d in t.imports(f)} - modules.keys())
    t.require(len(targets) == 14, "need all fourteen targets")
    contents = "import Lean\n" + "".join(f"import {name}\n" for name in targets)
    names = ", ".join(chr(96) + n for n in targets)
    contents += f"""
set_option warningAsError true
open Lean in
run_cmd do
  let env ← getEnv
  for n in [{names}] do
    unless (env.getModuleIdx? n).isSome do throwError "missing imported module {{n}}"
"""
    module = "EarlyImports"
    file = path / (module + ".lean")
    file.write_bytes(contents.encode())
    t.require(t.imports(file) == ["Lean", *targets], "wrong probe imports")
    args = [*cmd, *t.AUDIT, file.name]
    t.clean_lean("import probe", t.run(args, path, isolated, path / "imports.log"))
    t.require(not list(obj.iterdir()), "unexpected object in isolated probe path")
    print("PASS 14 upstream imports in one environment, no earlier proof objects", flush=True)
    return isolated
