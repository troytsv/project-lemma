"""Join two independent import closures built from this workflow's source ZIP."""
from graphlib import TopologicalSorter
import json
import os
from pathlib import Path
import re
import shutil

from proof_inputs import (PIN, VERSION, checked_json, closure, file_hash, graph, output, require)


STARTS = {"tables": {"CBulk", "CTable"}, "six": {"SpecSix"}}
COUNTS = {"tables": 1070, "six": 2009, "join": 3318}
RECORD = "group.json"

# Real tasks in the proof. Run these as soon as their prerequisites permit.
EARLY = {
    "tables": ("CCoveData", "CCoveStep23", "CCoveStep32", "CCoveStep41", "CCoveStep50",
               "CFanStep30", "WCapeT27", "WCrestT97", "WPeakT176", "WBayT53",
               "WCapeT142", "WCrestT66", "WCapeT5", "WCapeV26g0", "WCrestV24g0", "WPeakT245"),
    "six": ("TinyNineV0607Data", "TinySixShortOddRule", "Eight29Proof148",
            "TinyNineV0403S4", "TinyNineV0607S5", "TinyFiveSevenV0403S1",
            "WeftDomain01", "Narrow", "StrandWeave"),
    "join": ("ReadSix", "EightJetKeys", "TinyEightHeadLedger", "TinyEightPortSpec",
             "EightQuietRearFirst", "WBaySort", "CFanFlagC", "EightHeadRiverEast1"),
}


def early_inputs(group, pins, restored):
    first = closure(graph(pins), EARLY[group]) | set(restored)
    return {n: row for n, row in pins.items() if n in first}


def partition(pins):
    deps = graph(pins)
    roots = {}
    parts = {group: {} for group in COUNTS}
    for n in TopologicalSorter(deps).static_order():
        roots[n] = set().union(*(roots[d] for d in deps[n])) if deps[n] else {n}
        group = next((g for g, seeds in STARTS.items() if roots[n] <= seeds), "join")
        parts[group][n] = pins[n]
    require({n for n in deps if not deps[n]} == {"CBulk", "CTable", "SpecSix", "FiniteRule"},
            "unexpected import roots")
    require({g: len(part) for g, part in parts.items()} == COUNTS, "wrong group sizes")
    for g in STARTS:
        require(all(set(deps[n]) <= parts[g].keys() for n in parts[g]), "incomplete group")
    return parts


def write_record(path, data):
    output(path, (json.dumps(data, sort_keys=True, indent=1) + "\n").encode())
    return file_hash(path)


def identity(cmd):
    run = os.environ["GITHUB_RUN_ID"]
    revision = os.environ["GITHUB_SHA"]
    archive = os.environ["SOURCE_035_SHA256"]
    require(os.environ.get("GITHUB_ACTIONS") == "true" and re.fullmatch("[1-9][0-9]*", run)
            and re.fullmatch("[0-9a-f]{40}", revision) and re.fullmatch("[0-9a-f]{64}", archive),
            "invalid workflow or source identity")
    return dict(schema=1, run=run, repository=os.environ["GITHUB_REPOSITORY"],
                revision=revision, source_zip_sha256=archive, sources_json_sha256=PIN,
                toolchain=VERSION, compiler_sha256=file_hash(Path(cmd[0])), flags=cmd[1:])


def entry(pins, hashes):
    # The inventory additionally identifies all external imports.
    deps = graph(pins)
    require(hashes.keys() == pins.keys(), "incomplete object set")
    return {n: dict(source=pins[n]["sha256"], object=hashes[n],
                    imports={d: hashes[d] for d in deps[n]}) for n in pins}


def publish(group, objects, pins, hashes, build):
    require(group in STARTS and len(hashes) == COUNTS[group], "invalid prefix")
    seal = write_record(objects / RECORD, dict(build=build, group=group,
                        attempt=os.environ["GITHUB_RUN_ATTEMPT"], modules=entry(pins, hashes)))
    # Enforce the download contract before uploading, including unexpected sidecars.
    read_group(objects, group, seal, pins, build)
    with open(os.environ["GITHUB_OUTPUT"], "a", encoding="ascii") as target:
        print("seal=" + seal, file=target)
    print(f"Built {group} group | {len(hashes)} objects | manifest {seal}", flush=True)


def read_group(folder, group, seal, pins, build):
    require(re.fullmatch("[0-9a-f]{64}", seal), "missing upstream manifest digest")
    names = {n + ".olean" for n in pins} | {RECORD, "lean-toolchain"}
    require(folder.is_dir() and not folder.is_symlink() and
            {f.name for f in folder.iterdir()} == names, f"{group} artifact layout")
    require(all(f.is_file() and not f.is_symlink() for f in folder.iterdir()),
            f"{group} artifact contains a link or directory")
    doc = checked_json(folder / RECORD, seal)
    require(doc.keys() == {"build", "group", "attempt", "modules"} and
            doc["build"] == build and doc["group"] == group and
            (folder / "lean-toolchain").read_text().strip() == VERSION,
            f"{group} revision, run, toolchain or archive mismatch")
    require(1 <= int(doc["attempt"]) <= int(os.environ["GITHUB_RUN_ATTEMPT"]),
            "invalid upstream attempt")
    hashes = {n: file_hash(folder / (n + ".olean")) for n in pins}
    require(doc["modules"] == entry(pins, hashes), f"{group} source, import or object mismatch")
    return hashes


def restore(objects, parts, build):
    base = Path(os.environ["RUNNER_TEMP"])
    checked = {}
    parents = {}
    for group in STARTS:
        folder = base / ("input-" + group)
        parents[group] = os.environ[group.upper() + "_035_SEAL"]
        hashes = read_group(folder, group, parents[group], parts[group], build)
        require(checked.keys().isdisjoint(hashes), "duplicate object across groups")
        checked.update(hashes)
    # All names come from the pinned source inventory. Keep only one disk copy.
    for group in STARTS:
        folder = base / ("input-" + group)
        for n in parts[group]:
            name = n + ".olean"
            os.link(folder / name, objects / name)
    write_record(base / "checked-groups.json", dict(build=build, parent_manifests=parents,
                                                  sizes=COUNTS, restored=len(checked)))
    return checked


def resources(work):
    disk = shutil.disk_usage(work).free
    status = {"free_bytes": disk}
    info = Path("/proc/meminfo")
    if info.exists():
        for line in info.read_text().splitlines():
            key, _, value = line.partition(":")
            if key in ("MemTotal", "MemAvailable", "SwapFree"):
                status[key] = value.strip()
    cgroup = Path("/sys/fs/cgroup")
    for key in ("memory.max", "memory.current", "memory.events"):
        path = cgroup / key
        if path.is_file():
            status[key] = path.read_text().strip()
    print("Runner", json.dumps(status, sort_keys=True), flush=True)
    return disk
