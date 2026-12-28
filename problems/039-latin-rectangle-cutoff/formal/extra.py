"""Preflight the 62 imports and challenge the three live dependency graphs."""
import json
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


def alter(log, source, dep, remove=False):
    changed = 0
    lines = log.splitlines()
    for i, line in enumerate(lines):
        if not line.startswith("LOCAL "):
            continue
        entry = json.loads(line[6:])
        if entry[1] != source:
            continue
        if remove:
            entry[3].remove(dep)
        else:
            if dep in entry[3]:
                raise ValueError(f"unmodified proof already uses {dep} directly at {source}")
            entry[3].append(dep)
        lines[i] = "LOCAL " + json.dumps(entry, separators=(",", ":"), ensure_ascii=False)
        changed += 1
    if changed > 1:
        raise ValueError(f"unexpected repeated target {source}")
    return "\n".join(lines) + "\n", changed


def test_forbidden(graphs, paths, doc, claims):
    import evidence as e
    expected = e.check_routes(graphs, paths, doc, claims)
    for source, dep, message in (
        ("LatinCutoff.fixed_ray", "LatinSelect.RestrictionRate", "conditional shortcut"),
        ("LatinCutoff.fixed_ray", "LatinSelect.CopyRate", "unexpected rate input for LatinCutoff.fixed_ray"),
        ("LatinRound.producer", "LatinGrowth.Stage", "producer depends on a consumer"),
    ):
        # Hold the required sets fixed. The modified edge must be present
        # in the joint graph and in every subgraph containing the source.
        damaged = {}
        restored = {}
        touched = []
        for name, graph in graphs.items():
            damaged[name], change = alter(graph, source, dep)
            if change:
                touched.append(name)
            restored[name], reverse = alter(damaged[name], source, dep, remove=True)
            if change != reverse:
                raise ValueError("broken restoration")
        if set(touched) != {"joint", "standard" if source.startswith("LatinCutoff.") else "rounded"}:
            raise ValueError(f"wrong graph set {touched}")
        try:
            e.check_routes(damaged, paths, doc, claims)
        except ValueError as err:
            if str(err) != message:
                raise ValueError(f"wrong rejection of {source} -> {dep}: {err}") from err
        else:
            raise ValueError(f"accepted prohibited edge {source} -> {dep}")
        if e.check_routes(restored, paths, doc, claims) != expected:
            raise ValueError("authentic neighbor failed")
        print(f"REJECT {source} -> {dep} | {message} | restored neighbor passed")


def early(t, modules, path, lean, packages, hashes, overlay=None):
    cmd, env, libs = t.upstream(lean, packages, modules, overlay)
    path.mkdir(parents=True, exist_ok=False)
    obj = path / "objects"
    obj.mkdir()
    isolated = t.isolated(env, obj, libs)
    isolated.update({k: str(path) for k in ("TMPDIR", "TMP", "TEMP")})
    targets = sorted({d for f in modules.values() for d in t.imports(f)} - modules.keys())
    t.require(len(targets) == 62, "need 62 targets")
    contents = "import Lean\n" + "".join(f"import {name}\n" for name in targets)
    names = ", ".join(chr(96) + n for n in targets)
    contents += f"""
set_option warningAsError true
open Lean in
run_cmd do
  let env ← getEnv
  for n in [{names}] do
    unless (env.getModuleIdx? n).isSome do throwError "missing imported module {{n}}"
  if (env.getModuleIdx? {chr(96)}Mathlib.Combinatorics.Hall.Finite).isSome then
    throwError "original Hall module conflicts with this proof"
"""
    module = "EarlyImports"
    file = path / (module + ".lean")
    file.write_bytes(contents.encode())
    args = [*cmd, *t.AUDIT, *t.options(path, module, overlay), file.name]
    t.clean_lean("import probe", t.run(args, path, isolated, path / "imports.log"))
    t.require(not list(obj.iterdir()), "unexpected object in isolated probe path")
    print("PASS 62 upstream imports in one environment, no earlier proof objects", flush=True)
    import checks
    checks.finite(path, isolated, hashes)
