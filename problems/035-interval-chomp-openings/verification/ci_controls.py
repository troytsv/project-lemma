"""Exercise the CI handoff on inert bytes. No Lean evidence is produced."""
import json
import os
from pathlib import Path
from subprocess import CompletedProcess
import sys
from tempfile import TemporaryDirectory
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "formal"))
import ci_groups as ci
from proof_inputs import closure, graph, inventory, require
from proof_build import LARGE_REDUCTIONS, build, compiler_environment, headroom, heavy_module


def reject(label, check, diagnostic):
    try:
        check()
    except ValueError as exc:
        if diagnostic not in str(exc):
            raise
    else:
        raise AssertionError(f"allowed {label}")
    print("Rejected", label)


def compiler_settings():
    for system, expected in (("linux", "1"), ("win32", "8"), ("darwin", "8")):
        with patch.object(sys, "platform", system), patch.dict(os.environ, MALLOC_ARENA_MAX="8"):
            compiler_environment(Path("objects"))
            require(os.environ["MALLOC_ARENA_MAX"] == expected, "allocator arena limit")
            require(os.environ["LEAN_PATH"] == "objects" and os.environ["LEAN_NUM_THREADS"] == "1",
                    "compiler path and worker count")


def plans():
    all_pins, _ = inventory()
    parts = ci.partition(all_pins)
    deps = graph(all_pins)
    needed = closure(deps, parts["join"])
    restored = parts["six"].keys() | parts["tables"].keys()
    require(len(restored) == 3079 and len(needed & restored) == 3064,
            "coverage must include the fifteen parents outside the final compilation path")
    require(restored | parts["join"].keys() == all_pins.keys(), "group partition")
    for group, count in (("tables", 49), ("six", 136), ("join", 104)):
        imported = restored if group == "join" else set()
        inputs = all_pins if imported else parts[group]
        first = ci.early_inputs(group, inputs, imported)
        require(len(first) == len(imported) + count and imported <= first.keys()
                and closure(deps, first) == first.keys(), "early import coverage")
        require(set(ci.EARLY[group]) <= first.keys() - imported, "missing early compile")
    steps = {n for n in all_pins if n.startswith("CCoveStep")}
    require(len(steps) == 53 and "CCoveStep23" in ci.EARLY["tables"], "missing table steps")
    solo = steps | LARGE_REDUCTIONS
    require(solo <= all_pins.keys() and all(heavy_module(all_pins, deps, {}, n) for n in solo),
            "missing or parallel large reduction")
    require([len(solo & parts[g].keys()) for g in ("tables", "six", "join")] == [108, 8, 11],
            "large reduction assignment")
    require({"WCapeT142", "WCrestT66"} <= solo.intersection(ci.EARLY["tables"]),
            "late wide-table stress check")
    require(len(closure(deps, ["ReadSix"])) == 1050, "large import control")
    for name in ("EightJetKeys", "TinyEightHeadLedger", "TinyEightPortSpec"):
        require(all(set(deps[name]) & parts[g].keys() for g in ("six", "tables")),
                f"{name}: cross-group import control")
    # Forgetting the size of an already built dependency makes the child light.
    small = {"Child": {"bytes": 512}}
    imported = {"Parent": 512 * 2**20 + 1}
    require(heavy_module(small, {"Child": ["Parent"], "Parent": []}, imported, "Child")
            and not heavy_module(small, {"Child": []}, imported, "Child"), "lost heavy ancestry")


def kernel_limit(tmp, fault):
    """A dependency must wait for a fresh clean compile after a memory error."""
    root = tmp / fault
    root.mkdir()
    objects = root / "objects"
    objects.mkdir()
    pins = {}
    for name, imports in (("Base", []), ("First", ["Base"]), ("Peer", ["Base"]),
                          ("Next", ["First"])):
        src = root / (name + ".lean")
        src.write_text(name, encoding="utf-8")
        pins[name] = dict(imports=imports, sha256=ci.file_hash(src), reports=1, bytes=len(name))
    base = objects / "Base.olean"
    base.write_bytes(b"Base")
    restored = {"Base": ci.file_hash(base)}
    calls = []
    failed = b"First.lean:18:8: error: (kernel) excessive memory consumption detected\n"

    def process(args, cwd, **kwargs):
        name = args[-1].stem
        target = cwd / args[-2]
        calls.append((name, args[1]))
        if len(calls) == 1 or fault == "again":
            if fault == "partial":
                target.write_bytes(b"unverified")
            if fault == "changed":
                args[-1].write_bytes(b"changed")
            message = b"type mismatch" if fault == "ordinary" else failed
            return CompletedProcess(args, 1, message)
        if name == "Next":
            require((objects / "First.olean").read_bytes() == b"First", "early import")
        target.write_bytes(name.encode())
        report = b"'ok' depends on axioms: [propext]\n"
        if fault == "axiom":
            report = report.replace(b"propext", b"sorryAx")
        return CompletedProcess(args, 0, report)

    with patch.object(sys, "platform", "linux"), patch("proof_build.subprocess.run", process):
        try:
            hashes = build(["lean"], root, objects, root, pins, 1, restored=restored)
        finally:
            if fault != "pass":
                if fault in {"again", "partial"}:
                    require((root / "compile/First.terminal.memory.log").read_bytes() == failed,
                            "lost terminal memory failure")
                attempts = 2 if fault in {"again", "axiom"} else 1
                require(len(calls) == attempts and not (root / "objects.json").exists(),
                        "wrong retry count or premature manifest")
    require(calls == [("First", "-M6144"), ("First", "-M12288"),
                      ("Next", "-M6144"), ("Peer", "-M12288")],
            "retry or release order")
    require((root / "compile/First.memory.log").read_bytes() == failed, "lost memory failure")
    require(all(hashes[n] == ci.file_hash(objects / (n + ".olean")) for n in pins),
            "bad recovered manifest")


def fixture(tmp):
    info, limit, used = (tmp / n for n in ("meminfo", "memory.max", "memory.current"))
    info.write_text("MemAvailable: 12582912 kB\n")
    used.write_text(str(7 * 2**30))
    limit.write_text("max\n")
    require(headroom(info, tmp), "unbounded runner")
    limit.write_text(str(13 * 2**30))
    require(headroom(info, tmp), "exactly one light slot available")
    used.write_text(str(7 * 2**30 + 1))
    require(not headroom(info, tmp), "ignored container pressure")
    limit.write_text("max\n")
    info.write_text("MemAvailable: 6291455 kB\n")
    require(not headroom(info, tmp), "ignored host pressure")
    folder = tmp / "input-tables"
    folder.mkdir()
    names = ("Alpha", "Beta")
    pins = {n: {"imports": list(names[:i]), "sha256": ci.file_hash(Path(__file__))}
            for i, n in enumerate(names)}
    (folder / "lean-toolchain").write_text(ci.VERSION + "\n", encoding="ascii")
    for name in names:
        (folder / (name + ".olean")).write_bytes(("test only " + name).encode())
    build = {"run": "456", "revision": "a"*40, "source_zip_sha256": "d"*64,
             "compiler_sha256": "e"*64}
    hashes = {n: ci.file_hash(folder / (n + ".olean")) for n in names}
    doc = dict(build=build, group="tables", attempt="1", modules=ci.entry(pins, hashes))
    seal = ci.write_record(folder / ci.RECORD, doc)

    def read(want=seal, expected=build):
        return ci.read_group(folder, "tables", want, pins, expected)

    require(read() == hashes, "valid group failed")
    sidecar = folder / "Alpha.olean.private"
    sidecar.write_bytes(b"unexpected")
    reject("undeclared sidecar", read, "layout")
    sidecar.unlink()
    for key in build:
        reject(key, lambda: read(expected={**build, key: "0"}), "mismatch")
    reject("unbound manifest", lambda: read("0"*64), "SHA-256")
    reject("empty job output", lambda: read(""), "upstream manifest")
    nested = tmp / "outer"
    nested.mkdir()
    (nested / "objects").mkdir()
    reject("nested download", lambda: ci.read_group(nested, "tables", seal, pins, build), "layout")
    obj = folder / "Alpha.olean"
    copy = obj.read_bytes()
    obj.rename(tmp / "saved")
    reject("missing parent", read, "layout")
    obj.write_bytes(copy + b"!")
    reject("changed parent", read, "object mismatch")
    obj.write_bytes(copy)
    require(read() == hashes, "object repair")
    manifest = folder / ci.RECORD
    orig = manifest.read_bytes()
    for label, change, why in (
        ("cross-group substitution", lambda data: data.update(group="six"), "mismatch"),
        ("later run attempt", lambda data: data.update(attempt="3"), "upstream attempt"),
        ("changed source", lambda data: data["modules"]["Alpha"].update(source="bad"), "source"),
        ("lost dependency", lambda data: data["modules"]["Beta"]["imports"].clear(), "import"),
    ):
        alt = json.loads(orig)
        change(alt)
        manifest.write_text(json.dumps(alt), encoding="utf-8")
        reject(label, lambda: read(ci.file_hash(manifest)), why)
    manifest.write_bytes(orig)
    require(read() == hashes, "manifest repair")


if __name__ == "__main__":
    compiler_settings()
    plans()
    with TemporaryDirectory() as directory, patch.dict(os.environ, GITHUB_RUN_ATTEMPT="2"):
        fixture(Path(directory))
        kernel_limit(Path(directory), "pass")
        for fault, why in (("again", "Lean memory limit"), ("partial", "Lean memory limit"),
                           ("ordinary", "type mismatch"), ("changed", "changed source"),
                           ("axiom", "unexpected axiom")):
            reject(fault, lambda: kernel_limit(Path(directory), fault), why)
    print("Partition and artifact controls passed.")
