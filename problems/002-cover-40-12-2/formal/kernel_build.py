"""Build a Lean module DAG with checked manifests and optional local resume receipts."""

import argparse
from collections import deque
from concurrent.futures import FIRST_COMPLETED, ThreadPoolExecutor, wait
from contextlib import contextmanager
from graphlib import TopologicalSorter
from hashlib import sha256
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile
from time import monotonic


HERE = Path(__file__).resolve().parent
TOOLCHAIN = HERE.parent.parent / "001-mills-number-14" / "formal" / "lean-toolchain"
FLAGS = ("-j1", "-DwarningAsError=true")
ARTIFACT_SUFFIXES = (".olean", ".olean.private", ".olean.server", ".ir", ".ir.sig")
MODULE = re.compile(r"[A-Za-z_][A-Za-z0-9_]*\Z")


def digest(path):
    hash_ = sha256()
    with path.open("rb") as stream:
        for block in iter(lambda: stream.read(1024 * 1024), b""):
            hash_.update(block)
    return hash_.hexdigest()


def key_of(data):
    return sha256(json.dumps(data, sort_keys=True, separators=(",", ":")).encode()).hexdigest()


def lean_tool(executable):
    located = shutil.which(executable)
    if located is None:
        raise FileNotFoundError(executable)
    prefix = subprocess.check_output([located, "--print-prefix"], text=True, encoding="utf-8").strip()
    lean = str((Path(prefix) / "bin" / ("lean.exe" if os.name == "nt" else "lean")).resolve())
    pinned = TOOLCHAIN.read_text(encoding="utf-8").strip().split(":v")[-1]
    version = subprocess.check_output([lean, "--version"], text=True, encoding="utf-8").strip()
    if not re.match(rf"Lean \(version {re.escape(pinned)}(?:,|\))", version):
        raise ValueError(f"Expected Lean {pinned}. Found {version}")
    return lean, version


def scan_sources(root):
    sources = {}
    for path in sorted(root.rglob("*.lean")):
        relative = path.relative_to(root)
        if any(part.startswith(".") for part in relative.parts):
            continue
        if not MODULE.fullmatch(path.stem):
            raise ValueError(f"unsupported flat module name: {relative}")
        if path.stem in sources:
            raise ValueError(f"duplicate module {path.stem}: {sources[path.stem]} and {path}")
        sources[path.stem] = path
    return sources


def read_imports(lean, sources, cwd=None):
    """Use Lean's import parser, which handles comments and module visibility."""
    result = subprocess.run(
        [lean, "--deps-json", "--stdin"], cwd=cwd,
        input="".join(f"{path}\n" for path in sources.values()),
        capture_output=True, text=True, encoding="utf-8", check=True,
    )
    parsed = json.loads(result.stdout)["imports"]
    if len(parsed) != len(sources):
        raise ValueError("Lean dependency parser returned the wrong number of headers")
    imports = {}
    for name, header in zip(sources, parsed, strict=True):
        if header["errors"] or "result" not in header:
            raise ValueError(f"Lean import header failed for {name}: {header['errors']}")
        imports[name] = {record["module"] for record in header["result"]["imports"]}
    return imports


def source_imports(lean, stage, names):
    return read_imports(lean, {name: stage / f'{name}.lean' for name in names}, cwd=stage)


def verify_manifests(manifests, sources, source_hashes, imports):
    for path in manifests:
        manifest = json.loads(path.read_text(encoding="utf-8"))
        recorded = set()
        for record in manifest["modules"]:
            name = record["module"]
            if name in recorded or not MODULE.fullmatch(name):
                raise ValueError(f"{path}: invalid or duplicate module {name}")
            recorded.add(name)
            expected_source = path.parent / f"{name}.lean"
            if name not in sources or sources[name].resolve() != expected_source.resolve():
                raise ValueError(f"{path}: missing manifest source {expected_source}")
            if source_hashes[name] != record["sha256"]:
                raise ValueError(f"{path}: source hash changed for {name}")
            # Lean inserts Init into ordinary headers even when not written.
            if imports[name] - {"Init"} != set(record["imports"]) - {"Init"}:
                raise ValueError(f"{path}: manifest imports disagree with Lean for {name}")
        if manifest["final_module"] not in recorded:
            raise ValueError(f"{path}: final module is absent from its manifest")


@contextmanager
def output_lock(output):
    """The OS releases this lock even if a runner is interrupted."""
    with (output / ".kernel-build.lock").open("a+b") as stream:
        if stream.tell() == 0:
            stream.write(b"\0")
            stream.flush()
        stream.seek(0)
        try:
            if os.name == "nt":
                import msvcrt
                msvcrt.locking(stream.fileno(), msvcrt.LK_NBLCK, 1)
            else:
                import fcntl
                fcntl.flock(stream, fcntl.LOCK_EX | fcntl.LOCK_NB)
        except OSError as exc:
            raise ValueError(f"output directory already has an active build: {output}") from exc
        yield


def external_key(lean, version, roots, *, portable=False):
    """Hash the full imported library surface, including indirect imports."""
    lib = Path(subprocess.check_output([lean, "--print-libdir"], text=True).strip()).resolve()
    binary_dir = Path(subprocess.check_output([lean, "--print-prefix"], text=True).strip()) / "bin"
    libraries = []
    for root in (*roots, lib):
        entries = [(path.relative_to(root).as_posix(), digest(path)) for path in sorted(root.rglob("*"))
                   if path.is_file() and path.name.endswith(ARTIFACT_SUFFIXES + (".dll", ".so", ".dylib"))]
        libraries.append((None if portable else str(root), entries))
    binaries = [(path.name, digest(path)) for path in sorted(binary_dir.iterdir())
                if path.is_file() and path.suffix.lower() in {".dll", ".so", ".dylib"}]
    return key_of((version, digest(Path(lean)), None if portable else str(lib), binaries, FLAGS, libraries))


def build(sources, output, lean, version, env, *, workers=1, resume=False, manifests=()):
    """Compile all selected local modules. A fresh build never reads receipts."""
    if not sources or workers < 1:
        raise ValueError("expected at least one source module and one worker")
    output = output.resolve()
    output.mkdir(parents=True, exist_ok=True)
    roots = tuple(Path(p).resolve() for p in env.get("LEAN_PATH", "").split(os.pathsep) if p)
    if any(output.is_relative_to(root) or root.is_relative_to(output) for root in roots):
        raise ValueError("output directory and inherited library roots must not overlap")
    env = dict(env, LEAN_PATH=os.pathsep.join(map(str, (output, *roots))), LEAN_NUM_THREADS="1")
    allowed_artifacts = {name + suffix for name in sources for suffix in ARTIFACT_SUFFIXES}
    with output_lock(output), tempfile.TemporaryDirectory(prefix=".sources-", dir=output) as temp:
        unknown = [path.relative_to(output).as_posix() for path in output.rglob("*")
                   if path.is_file() and path.name.endswith(ARTIFACT_SUFFIXES)
                   and not any(part.startswith(".") for part in path.relative_to(output).parts)
                   and (path.parent != output or path.name not in allowed_artifacts)]
        if unknown:
            raise ValueError(f"unrelated artifacts in build output: {', '.join(sorted(unknown))}")
        if not resume and any((output / p).exists() for p in allowed_artifacts):
            raise ValueError("fresh builds require an output without Lean artifacts")
        stage = Path(temp)
        source_hashes = {}
        for name, source in sources.items():
            contents = source.read_bytes()
            (stage / f"{name}.lean").write_bytes(contents)
            source_hashes[name] = sha256(contents).hexdigest()
        imports = source_imports(lean, stage, sources)
        verify_manifests(manifests, sources, source_hashes, imports)
        graph = TopologicalSorter({name: sorted(deps & sources.keys()) for name, deps in imports.items()})
        graph.prepare()
        closure = external_key(lean, version, roots) if resume else None
        receipts = run_graph(sources, output, stage, lean, env, workers, resume, source_hashes, imports, graph, closure)
        if resume and external_key(lean, version, roots) != closure:
            for name in receipts:
                (output / f"{name}.json").unlink(missing_ok=True)
            raise ValueError("external Lean libraries changed during the build; receipts invalidated")
        return receipts


def run_graph(sources, output, stage, lean, env, workers, resume, source_hashes, imports, graph, closure):
    def artifacts(name):
        return [name + suffix for suffix in ARTIFACT_SUFFIXES if (output / (name + suffix)).is_file()]

    def compile_one(name, build_key):
        stamp = output / f"{name}.json"
        if resume and stamp.is_file():
            try:
                receipt = json.loads(stamp.read_text(encoding="utf-8"))
                actual = {p: digest(output / p) for p in artifacts(name)}
                if (receipt.get("build_key") == build_key and receipt.get("source_sha256") == source_hashes[name]
                        and receipt.get("artifacts") == actual
                        and f"{name}.olean" in actual):
                    return "REUSE", receipt
            except (OSError, ValueError, AttributeError):
                pass
        started = monotonic()
        log = output / f"{name}.log"
        with tempfile.TemporaryDirectory(prefix=".artifact-", dir=stage) as temp:
            private = Path(temp)
            with log.open("wb") as stream:
                result = subprocess.run(
                    [lean, *FLAGS, "-o", str(private / f"{name}.olean"), f"{name}.lean"],
                    cwd=stage, env=env, stdin=subprocess.DEVNULL, stdout=stream, stderr=subprocess.STDOUT,
                )
            if result.returncode:
                tail = log.read_text(encoding="utf-8", errors="replace")[-2400:]
                raise ValueError(f"{name} failed (log {log}):\n{tail}")
            produced = {name + s for s in ARTIFACT_SUFFIXES if (private / (name + s)).is_file()}
            if f"{name}.olean" not in produced:
                raise ValueError(f"{name} finished without an .olean")
            # Commit the receipt after the artifact set, so interruptions cannot
            # leave a matching receipt for incomplete output.
            stamp.unlink(missing_ok=True)
            for obsolete in set(artifacts(name)) - produced:
                (output / obsolete).unlink()
            checksums = {}
            for file in sorted(produced):
                checksums[file] = digest(private / file)
                (private / file).replace(output / file)
        receipt = {"module": name, "build_key": build_key, "source_sha256": source_hashes[name], "artifacts": checksums,
                   "seconds": round(monotonic() - started, 3)}
        if resume:
            pending = stamp.with_suffix(".json.tmp")
            pending.write_text(json.dumps(receipt) + "\n", encoding="utf-8")
            pending.replace(stamp)
        return "PASS", receipt

    active, pending, done = {}, deque(), {}
    with ThreadPoolExecutor(max_workers=workers) as executor:
        while graph.is_active():
            pending.extend(graph.get_ready())
            while pending and len(active) < workers:
                name = pending.popleft()
                dependency_keys = [(dep, done[dep]["build_key"], done[dep]["artifacts"])
                                   for dep in sorted(imports[name] & sources.keys())]
                build_key = key_of((closure, source_hashes[name], sorted(imports[name]), dependency_keys))
                active[executor.submit(compile_one, name, build_key)] = name
            finished, _ = wait(active, return_when=FIRST_COMPLETED)
            for future in finished:
                name = active.pop(future)
                event, receipt = future.result()
                done[name] = receipt
                graph.done(name)
                print(f"{event} {len(done)}/{len(sources)} {name} sha256={source_hashes[name]} "
                      f"seconds={receipt['seconds']}", flush=True)
    return done


def stage_orbits(index, destination, only=None):
    """Rehydrate published orbit certificates and generate their Lean joins without search."""
    checkpoint = HERE.parent / "checkpoint4"
    cases = sorted(json.loads(index.read_bytes())["cases"], key=lambda item: item["case"])
    if [entry["case"] for entry in cases] != list(range(1, 16)):
        raise ValueError("orbit archive index must cover exactly cases 1 to 15")
    command = [sys.executable, "-B", str(checkpoint / "emit_marked_clean_orbits.py")]
    if only is None:
        options = ["--thaw-index", str(index)]
    else:
        cases = [entry for entry in cases if entry["case"] == only]
        if len(cases) != 1:
            raise ValueError(f"unknown orbit case {only}")
        entry = cases[0]
        name = f"case{only:02}.zip"
        if entry["archive"] != name:
            raise ValueError(f"noncanonical archive name for case {only}")
        options = ["--thaw", str(index.with_name(name)), "--sha256", entry["sha256"]]
    subprocess.run([*command, *options, "--output", str(destination)], check=True)
    for entry in cases:
        number = entry["case"]
        folder = destination / f"case{number}"
        plan = folder / f"case{number}-clean-orbits.json"
        subprocess.run(
            [sys.executable, "-B", str(checkpoint / "assemble_sample_orbits.py"), str(plan), str(folder)],
            check=True,
        )
    return scan_sources(destination), sorted(destination.rglob("manifest.json"))


def include_generated(sources, generated):
    overlap = sources.keys() & generated.keys()
    if overlap:
        raise ValueError(f"generated modules shadow supplied sources: {', '.join(sorted(overlap))}")
    return {**sources, **generated}

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("sources", type=Path, help="directory containing the generated Lean source DAG")
    parser.add_argument("output", type=Path, help="dedicated artifact directory")
    parser.add_argument("--lean", default="lean", help="Lean executable, checked against the pinned version")
    parser.add_argument("--workers", type=int, default=1)
    parser.add_argument("--orbit-index", type=Path, help="thaw frozen layout certificates before building")
    parser.add_argument("--fresh", action="store_true", help="require empty artifacts instead of reusing receipts")
    args = parser.parse_args()
    root = args.sources.resolve()
    lean, version = lean_tool(args.lean)
    print(version, flush=True)
    sources = scan_sources(root)
    manifests = sorted(root.rglob("manifest.json"))
    with tempfile.TemporaryDirectory(prefix="lemma-orbit-source-") as temp:
        if args.orbit_index is not None:
            generated, generated_manifests = stage_orbits(args.orbit_index.resolve(), Path(temp))
            sources = include_generated(sources, generated)
            manifests += generated_manifests
        build(sources, args.output, lean, version, os.environ, workers=args.workers,
              resume=not args.fresh, manifests=manifests)
        print(f"COMPLETE {len(sources)} modules", flush=True)


if __name__ == "__main__":
    try:
        main()
    except (KeyError, ValueError, OSError, subprocess.CalledProcessError) as exc:
        print(f"Kernel build failed: {exc}", file=sys.stderr)
        raise SystemExit(1)
