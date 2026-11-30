"""Check a local Problem 002 release ZIP and replay its own Lean gate."""

import argparse
import json
import os
import re
import shutil
import subprocess
import sys
import tempfile
from hashlib import sha256
from pathlib import Path, PurePosixPath
from zipfile import ZipFile

from kernel_build import digest
from kernel_shards import library_env

REPO = Path(__file__).resolve().parents[3]
sys.path.insert(0, str(REPO / "tools/skills/project-lemma-publication/scripts"))
from audit_release import PROBLEM_002, verify_archive

UPSTREAM = Path("problems/001-mills-number-14/formal")
INVENTORY = Path(PROBLEM_002) / "formal/theorem-contracts.json"


def git(directory, *args):
    return subprocess.check_output(["git", "-C", str(directory), *args], encoding="utf-8").strip()


def extract_verified(archive, scratch, revision):
    match = re.fullmatch(r"([a-z0-9-]+-v\d+\.\d+\.\d+)-sources\.zip", archive.name)
    if not match:
        raise ValueError("expected the canonical tag-based source ZIP name")
    tag = match[1]
    pdf = archive.with_name(tag + ".pdf")
    hashes = {p.name: digest(p) for p in (archive, pdf)}
    lines = archive.with_name("SHA256SUMS.txt").read_text(encoding="ascii").splitlines()
    if len(lines) != 2 or set(lines) != {f"{h}  {p}" for p, h in hashes.items()}:
        raise ValueError("local PDF/source ZIP SHA256SUMS mismatch")
    commit = git(REPO, "rev-parse", "--verify", "--end-of-options", revision + "^{commit}")
    with tempfile.TemporaryDirectory(dir=scratch) as temp:
        tar = Path(temp) / "tagged.tar"
        subprocess.run(["git", "-C", str(REPO), "archive", "--format=tar",
                        "--output", str(tar), commit], check=True)
        verify_archive(archive, tar, commit, PROBLEM_002, tag, pdf.read_bytes())
    extracted = scratch / "extracted"
    with ZipFile(archive) as bundle:
        for entry in bundle.infolist():
            path = PurePosixPath(entry.filename)
            if (path.parts[0] != tag or len(path.parts) < 2 or ".." in path.parts
                    or "\\" in entry.filename or ":" in entry.filename):
                raise ValueError(f"nonportable archive path: {entry.filename}")
            if entry.filename.endswith((".olean", ".olean.private", ".olean.server", ".ir", ".ir.sig")):
                raise ValueError(f"archive contains precompiled Lean artifacts: {entry.filename}")
            target = extracted.joinpath(*path.parts[1:])
            target.parent.mkdir(parents=True, exist_ok=True)
            with bundle.open(entry) as data, target.open("xb") as out:
                shutil.copyfileobj(data, out)
    # Concurrent edits must not invalidate the earlier byte comparison.
    if digest(archive) != hashes[archive.name]:
        raise ValueError("archive changed during staging")
    return extracted, {"commit": commit, "archive_sha256": hashes[archive.name], "assets": hashes}


def upstream_environment(extracted, upstream):
    shipped = extracted / UPSTREAM
    for source in shipped.rglob("*"):
        if source.is_file() and (source.suffix == ".lean" or source.name in {"lean-toolchain", "lake-manifest.json", "lakefile.toml"}):
            other = upstream / source.relative_to(shipped)
            if digest(source) != digest(other):
                raise ValueError(f"prepared upstream source differs from the archive: {other}")
    lake = upstream / ".lake"
    roots = (lake / "build/lib/lean",)
    pins = json.loads((shipped / "lake-manifest.json").read_bytes())["packages"]
    for dep in sorted(pins, key=lambda item: lake / "packages" / item["name"]):
        package = lake / "packages" / dep["name"]
        if git(package, "rev-parse", "HEAD") != dep["rev"]:
            raise ValueError(f"prepared upstream revision differs for {dep['name']}")
        lib = package / ".lake/build/lib/lean"
        if lib.is_dir():
            roots += (lib,)
    if not all((roots[0] / f"{name}.olean").is_file() for name in ("L14", "Solution")):
        raise ValueError("the pinned Problem 001 L14 and Solution artifacts must be prepared first")
    return roots, dict(os.environ, LEAN_PATH=os.pathsep.join(map(str, roots)))


def match_frozen_inputs(run, extracted, replay):
    """Recover exact checkout bytes from an already Git-verified raw archive."""
    snapshot = json.loads((run / "snapshot.json").read_bytes())
    converted = []
    shutil.copytree(extracted, replay)
    for name, checksum in snapshot.items():
        path = replay / name
        contents = path.read_bytes()
        if sha256(contents).hexdigest() == checksum:
            continue
        checkout = (run / "source" / name).read_bytes()
        if sha256(checkout).hexdigest() != checksum:
            raise ValueError(f"frozen input digest changed: {name}")
        if contents.replace(b"\r\n", b"\n") == checkout.replace(b"\r\n", b"\n"):
            path.write_bytes(checkout)
            converted.append(name)
            continue
        if name != INVENTORY.as_posix():
            raise ValueError(f"archive differs from the frozen input: {name}")
        frozen = json.loads(checkout)
        extended = json.loads(contents)
        if (len(frozen["claims"]) != 39 or any(extended[key][:len(frozen[key])] != frozen[key]
                                              for key in ("imports", "claims"))):
            raise ValueError("archive inventory must preserve the frozen 39 contracts and imports in order")
    return {"frozen_input_files": len(snapshot), "checkout_crlf_inputs": converted}


def seed_completed_rebuild(run, sources, output, k, lean, version, roots):
    """Authenticate the frozen inputs and require every old proof receipt to remain valid."""
    finished = json.loads((run / "final.json").read_bytes())
    if (finished.get("gate_exit") != 0 or finished["snapshot_sha256"] != digest(run / "snapshot.json")
            or finished["gate_sha256"] != digest(run / "gate.log")):
        raise ValueError("the earlier empty-start rebuild has no matching successful final receipt")
    prior = run / "proofs"
    rebuilt = (run / "rebuild.log").read_text(encoding="utf-8")
    if not re.search(r"^BUILD_BEGIN .* existing_oleans=0$", rebuilt, re.MULTILINE):
        raise ValueError("the earlier rebuild does not document an empty start")
    receipts = list(prior.glob("*.json"))
    if len(receipts) != finished["modules"]:
        raise ValueError("the earlier build receipts are incomplete")
    imports = k.read_imports(lean, sources)
    context = k.external_key(lean, version, roots)
    records = {path.stem: json.loads(path.read_bytes()) for path in receipts}
    for path in receipts:
        name = path.stem
        record = records[name]
        if name not in sources or record.get("source_sha256") != digest(sources[name]):
            raise ValueError(f"archive omitted or replaced the previously rebuilt Lean source: {name}")
        deps = [(dep, records[dep]["build_key"], records[dep]["artifacts"])
                for dep in sorted(imports[name] & sources.keys())]
        key = k.key_of((context, record["source_sha256"], sorted(imports[name]), deps))
        if key != record["build_key"]:
            raise ValueError(f"archive dependency identity differs for {name}")
        files = record["artifacts"]
        if f"{name}.olean" not in files or any(not re.fullmatch(re.escape(name) + r"\.(olean(?:\.(?:private|server))?|ir(?:\.sig)?)", f)
                            or digest(prior / f) != h for f, h in files.items()):
            raise ValueError(f"earlier artifacts do not match their receipt: {name}")
    output.mkdir()
    for path in receipts:
        for f in records[path.stem]["artifacts"]:
            shutil.copyfile(prior / f, output / f)
        shutil.copyfile(path, output / path.name)
    return {"frozen_snapshot_sha256": finished["snapshot_sha256"],
            "frozen_gate_sha256": finished["gate_sha256"],
            "seeded_artifacts": len(records), "external_key": context}


def write_receipt(path, data):
    temporary = path.with_suffix(".tmp")
    temporary.write_text(json.dumps(data, indent=2) + "\n", encoding="utf-8")
    temporary.replace(path)


def verify_supplemental_library(k, extra, roots):
    """Disallow supplemental artifacts that would overlap a pinned library."""
    artifacts = {p.relative_to(extra) for p in extra.rglob("*")
                 if p.is_file() and p.name.endswith(k.ARTIFACT_SUFFIXES)}
    if not artifacts:
        raise ValueError("supplemental library has no Lean artifacts")
    for relative in artifacts:
        if relative.parts[0] != "Mathlib":
            raise ValueError(f"supplemental library contains a non-Mathlib artifact: {relative}")
        if any((root / relative).is_file() for root in roots):
            raise ValueError(f"supplemental library overlaps immutable dependencies: {relative}")
    return {path.as_posix(): digest(extra / path) for path in sorted(artifacts)}


def overlay_mathlib(extra, artifacts, scratch, roots):
    """Lean resolves a package from one root, so build an isolated merged Mathlib root."""
    mathlib, = (root for root in roots if (root / "Mathlib").is_dir())
    merged = scratch / "supplemental-mathlib"

    def copy_checked(source, target):
        shutil.copyfile(source, target)
        if digest(Path(source)) != digest(Path(target)):
            raise ValueError(f"prepared Mathlib copy differs from immutable dependency: {source}")

    shutil.copytree(mathlib, merged, copy_function=copy_checked)
    for name, checksum in artifacts.items():
        target = merged / name
        target.parent.mkdir(parents=True, exist_ok=True)
        with (extra / name).open("rb") as source, target.open("xb") as sink:
            shutil.copyfileobj(source, sink)
        if digest(target) != checksum:
            raise ValueError(f"supplemental artifact changed during staging: {name}")
    return tuple(merged if root == mathlib else root for root in roots)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("archive", type=Path)
    parser.add_argument("scratch", type=Path, help="new directory for receipt, extracted source and logs")
    parser.add_argument("--rev", required=True)
    parser.add_argument("--lean", default="lean")
    parser.add_argument("--upstream", type=Path, default=REPO / UPSTREAM,
                        help="locally prepared, pinned Problem 001 formal directory")
    parser.add_argument("--workers", type=int, default=1)
    parser.add_argument("--expect-contracts", type=int, default=42)
    parser.add_argument("--from-clean-run", type=Path,
                        help="seed receipts from a completed empty-start rebuild, rechecking source/dependency identity")
    parser.add_argument("--supplemental-library", type=Path,
                        help="locally prepared, pinned supplemental Lean artifacts for fresh leaves")
    parser.add_argument("--stage-only", action="store_true", help="verify bytes and extract without claiming a Lean gate pass")
    args = parser.parse_args()
    if args.supplemental_library and not args.from_clean_run:
        parser.error("--supplemental-library requires --from-clean-run")
    scratch = args.scratch.resolve()
    scratch.mkdir(parents=True)
    extracted, receipt = extract_verified(args.archive.resolve(), scratch, args.rev)
    problem = extracted / PROBLEM_002
    formal = problem / "formal"
    inventory = extracted / INVENTORY
    count = len(json.loads(inventory.read_bytes())["claims"])
    if count != args.expect_contracts:
        raise ValueError(f"expected {args.expect_contracts} theorem contracts, found {count}")
    receipt.update(status="staged-gate-pending", contracts=count, inventory_sha256=digest(inventory))
    result = scratch / "archive-audit.json"
    write_receipt(result, receipt)
    if args.from_clean_run:
        replay = scratch / "replay"
        receipt.update(match_frozen_inputs(args.from_clean_run.resolve(), extracted, replay))
        extracted = replay
        problem = extracted / PROBLEM_002
        formal = problem / "formal"
        inventory = extracted / INVENTORY
        receipt["replayed_inventory_sha256"] = digest(inventory)
        write_receipt(result, receipt)
    if args.stage_only:
        print(result)
        return 0
    # Load build/reconstruction logic from the verified archive, not the live checkout.
    from importlib.util import module_from_spec, spec_from_file_location
    spec = spec_from_file_location("archived_kernel_build", formal / "kernel_build.py")
    k = module_from_spec(spec)
    spec.loader.exec_module(k)
    roots, env = upstream_environment(extracted, args.upstream.resolve())
    lean, version = k.lean_tool(args.lean)
    output = scratch / "proofs"
    generated, manifests = k.stage_orbits(problem / "checkpoint4/orbit-certificates/index.json",
                                          scratch / "generated")
    sources = k.include_generated(k.scan_sources(problem), generated)
    build_sources = sources
    build_output = output
    build_env = env
    gate_roots = (output,)
    if args.from_clean_run:
        receipt.update(seed_completed_rebuild(args.from_clean_run.resolve(), sources, output, k, lean, version, roots))
        seeded = {p.stem for p in output.glob("*.json")}
        build_sources = {name: path for name, path in sources.items() if name not in seeded}
        build_output = scratch / "supplemental-proofs"
        build_output.mkdir()
        build_env = library_env(env, (output,))
        gate_roots = (build_output, output)
        manifests = ()
        if args.supplemental_library:
            extra = args.supplemental_library.resolve()
            libraries = (*roots, output, Path(subprocess.check_output(
                [lean, "--print-libdir"], text=True).strip()).resolve())
            artifacts = verify_supplemental_library(k, extra, libraries)
            extra_inventory = extra / "inventory.json"
            recorded = json.loads(extra_inventory.read_bytes())
            upstream_manifest = json.loads((extracted / UPSTREAM / "lake-manifest.json").read_bytes())
            mathlib_pin, = (p["rev"] for p in upstream_manifest["packages"] if p["name"] == "mathlib")
            if (f"commit {recorded['lean_commit']}," not in version or recorded["mathlib_pin"] != mathlib_pin
                    or recorded["mismatches"] or dict(recorded["supplement"]) != artifacts):
                raise ValueError("supplemental library differs from its pinned compilation receipt")
            receipt["supplemental_libraries"] = artifacts
            receipt["supplemental_library_receipt_sha256"] = digest(extra_inventory)
            merged_roots = overlay_mathlib(extra, receipt["supplemental_libraries"], scratch, roots)
            env = dict(env, LEAN_PATH=os.pathsep.join(map(str, merged_roots)))
            build_env = library_env(env, (output,))
            receipt["supplemented_external_key"] = k.external_key(lean, version, merged_roots)
        write_receipt(result, receipt)
    rebuild_log = scratch / "rebuild.log"
    with rebuild_log.open("w", encoding="utf-8") as stream:
        from contextlib import redirect_stdout
        with redirect_stdout(stream):
            if build_sources:
                k.build(build_sources, build_output, lean, version, build_env, workers=args.workers,
                        manifests=manifests)
    fresh = re.findall(r"^PASS \d+/\d+ (\S+) ", rebuild_log.read_text(encoding="utf-8"), re.MULTILINE)
    if set(fresh) != build_sources.keys():
        raise ValueError("rebuild log does not match the expected fresh proofs")
    bundled_gate = extracted / "tools/skills/project-lemma-publication/scripts/formal_gate.py"
    log = scratch / "gate.log"
    with log.open("wb") as stream:
        gate = subprocess.run([sys.executable, "-B", str(bundled_gate), str(inventory), "--", lean, "-j1"],
                              cwd=build_output, env=library_env(env, gate_roots), stdout=stream, stderr=subprocess.STDOUT)
    if args.from_clean_run and k.external_key(lean, version, roots) != receipt["external_key"]:
        raise ValueError("immutable dependencies changed during archive verification")
    if args.supplemental_library and k.external_key(lean, version, merged_roots) != receipt["supplemented_external_key"]:
        raise ValueError("supplemental Lean environment changed during archive verification")
    receipt.update(status="pass" if gate.returncode == 0 else "gate-failed",
                   gate_exit=gate.returncode, gate_sha256=digest(log), modules=len(sources), lean=version,
                   reused_modules=receipt.get("seeded_artifacts", 0), freshly_checked_modules=fresh,
                   rebuild_sha256=digest(rebuild_log))
    write_receipt(result, receipt)
    print(result)
    return gate.returncode


if __name__ == "__main__":
    try:
        raise SystemExit(main())
    except (KeyError, ValueError, OSError, subprocess.CalledProcessError) as exc:
        print(f"Local archive audit failed: {exc}", file=sys.stderr)
        raise SystemExit(1)
