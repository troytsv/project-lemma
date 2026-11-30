"""Source and artifact checks for splitting the clean proof build across jobs."""

import json
import os
from pathlib import Path

from kernel_build import ARTIFACT_SUFFIXES, digest, external_key, read_imports


def partition(lean, tracked, generated):
    """Share upstream support and defer tracked modules that import generated proofs."""
    if tracked.keys() & generated.keys():
        raise ValueError("generated Lean modules overlap tracked sources")
    dependencies = read_imports(lean, tracked)
    late = set(generated)
    while True:
        new = {name for name, imports in dependencies.items() if name not in late and imports & late}
        if not new:
            break
        late.update(new)
    support = {name: path for name, path in tracked.items() if name not in late}
    join = {name: path for name, path in tracked.items() if name in late}
    return support, join


def identity(lean, version, revision, env):
    roots = tuple(Path(p).resolve() for p in env.get("LEAN_PATH", "").split(os.pathsep) if p)
    return {"lean": version, "revision": revision, "run": env.get("GITHUB_RUN_ID"),
            "upstream_artifact_sha256": external_key(lean, version, roots, portable=True)}


def library_env(env, directories):
    inherited = env.get("LEAN_PATH")
    return dict(env, LEAN_PATH=os.pathsep.join([*(str(path) for path in directories),
                                               *([inherited] if inherited else [])]))


def write_shard(directory, phase, context, receipts, parents):
    record = {
        "identity": context,
        "phase": phase,
        "sources": {name: data["source_sha256"] for name, data in receipts.items()},
        "modules": {name: data["artifacts"] for name, data in receipts.items()},
        "parents": parents,
    }
    path = directory / "proof-shard.json"
    temporary = path.with_suffix(".tmp")
    temporary.write_text(json.dumps(record, sort_keys=True, indent=2) + "\n", encoding="utf-8")
    temporary.replace(path)


def verify_shard(directory, phase, context, sources=None, parents=None):
    """Accept only the named run-produced shard, with its exact artifact set and digests."""
    path = directory / "proof-shard.json"
    record = json.loads(path.read_text(encoding="utf-8"))
    if record["identity"] != context or record["phase"] != phase or record["parents"] != (parents or {}):
        raise ValueError(f"{path}: shard identity or parent differs")
    if sources is not None and record["sources"] != {name: digest(item) for name, item in sources.items()}:
        raise ValueError(f"{path}: shard does not match the selected Lean sources")
    if record["sources"].keys() != record["modules"].keys():
        raise ValueError(f"{path}: source and artifact module inventory differ")
    expected = {}
    for name, files in record["modules"].items():
        allowed = {name + suffix for suffix in ARTIFACT_SUFFIXES}
        if not name.isidentifier() or f"{name}.olean" not in files or files.keys() - allowed:
            raise ValueError(f"{path}: invalid artifact set for {name}")
        expected.update(files)
    actual = {file.relative_to(directory).as_posix(): digest(file) for file in directory.rglob("*")
              if file.is_file() and file.name.endswith(ARTIFACT_SUFFIXES)}
    if actual != expected:
        raise ValueError(f"{path}: shard artifact digests or inventory differ")
    return digest(path)
