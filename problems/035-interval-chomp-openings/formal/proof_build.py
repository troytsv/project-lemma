"""Fresh, import-ordered compilation. Each Lean process builds exactly one module."""
from concurrent.futures import ThreadPoolExecutor, wait, FIRST_COMPLETED
from graphlib import TopologicalSorter
import hashlib
import heapq
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import time

from proof_inputs import closure, file_hash, graph, require


MIB = 2**20
LEAN_COMMIT = "611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9"
FLAGS = ["-j1", "-DwarningAsError=true"]
AXIOMS = {"propext", "Classical.choice", "Quot.sound"}


# These 13 modules print 15 types before their axiom reports. Each digest
# covers all the leading #check lines of one module, joined with a single LF.
PRINTED_TYPES = {
    "GapPassArcPlay": "8d3fb4b204a570bb24cd2939041cc7631ff5acf45afc79422275eae257ca17b7",
    "GapPassBig": "93cc78a1b7973e73dcf71fac6ae191a782cfd037edb803e6dfcfc747ea1c3d33",
    "GapPassBlock": "25cd147f929cf448c5ca77b5701ec8b0791c0876056af9726ca5c648b3c54ffa",
    "GapPassFilm": "5fb59306090308070127af08b1f59115fc7e5d0595da79a47d1c8692dbe113a9",
    "GapPassHome": "b3421d4513699200ccd78386d99e10e406b1e5b1d60a60aa794fd95216e4d80f",
    "GapPassNestPlay": "a2838b2b943897a78283a6a1c3c680ea7ee729668dfff7fd90fb28ac7c91ad48",
    "MiddlePass": "904b62f00e5fa6e69754ade5aada99ab1eb0fd7853e43b1c51cdb04618b7896f",
    "NearLineLaw": "bd39d6783e0001b7b7854e3f6cd154595a80c154fb442dfcbcf63323313c7761",
    "NearLineMiddlePass": "5fe84b362f59b9b52c90ff82e463968c728276479cf2bc8760a134a5e5342a4f",
    "RotorFour": "59276828a99403e99e2e44e9a7608e2bbdfc29be7dd96e7e5e5cb7fe6b24ab55",
    "TinySixEvenRule": "e394179896e03a8e1b9de1e4254ed42c35b15428ece5e2f0a947f15e3eefb363",
    "TinySixShortOddRule": "3faef2eb78d1083960a40b372db7e01f5bc02ce1d510792016d379f4e095e9df",
    "WetEnd": "c4f2f3a8f7152dc522a21875f74e78146cdcfb61cf6a999f31cbaf560702b02b"
}


class KernelMemoryLimit(ValueError):
    """A failed compiler process hit Lean's resident memory limit."""


def run(args, cwd, log, expected=0):
    job = subprocess.run(args, cwd=cwd, stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                         timeout=1800)
    log.write_bytes(job.stdout)
    text = job.stdout.decode("utf-8").replace("\r\n", "\n")
    if expected == 0 and job.returncode == 1 and "(kernel) excessive memory consumption detected" in text:
        raise KernelMemoryLimit(f"{log.name}: Lean memory limit\n{text[-4000:]}")
    require(job.returncode == expected,
            f"{log.name}: exit {job.returncode}, expected {expected}\n{text[-4000:]}")
    return text


def compiler_environment(objects):
    os.environ.update(LEAN_PATH=str(objects), LEAN_NUM_THREADS="1", PYTHONUTF8="1")
    for key in ("LEAN_SRC_PATH", "LEAN_SYSROOT", "LAKE_HOME"):
        os.environ.pop(key, None)
    if sys.platform == "linux":
        # Lean can use multiple threads even with -j1. On the Ubuntu runner,
        # one glibc arena brought WCapeT142 below the kernel memory limit.
        os.environ["MALLOC_ARENA_MAX"] = "1"


def compiler(lean, objects, pins):
    exe = shutil.which(lean)
    require(exe, "Supply --lean or put Lean 4.36.0 on PATH.")
    compiler_environment(objects)
    # Resolve any toolchain shim in the directory with the pinned lean-toolchain.
    prefix = Path(subprocess.check_output([Path(exe).absolute(), "--print-prefix"],
                                          cwd=objects, encoding="utf-8").strip())
    binary = prefix / "bin" / ("lean.exe" if os.name == "nt" else "lean")
    version = subprocess.check_output([binary, "--version"], cwd=objects, encoding="utf-8")
    require("version 4.36.0," in version and LEAN_COMMIT in version, version)
    print(version.strip(), "SHA-256", file_hash(binary))
    libs = {p.stem.casefold() for p in (prefix / "lib/lean").glob("*.olean")}
    require(not {n.casefold() for n in pins} & libs, "module shadows the compiler library")
    return [str(binary), *FLAGS]


def check_reports(text, count, name):
    lines = text.splitlines()
    if name in PRINTED_TYPES:
        prefix = len(lines) - count
        require(prefix > 0 and hashlib.sha256("\n".join(lines[:prefix]).encode("utf-8")).hexdigest()
                == PRINTED_TYPES[name], f"{name}: missing or changed #check output\n{text[:1500]}")
        lines = lines[prefix:]
    require(len(lines) == count, f"{name}: unexpected compiler output\n{text[-1500:]}")
    for line in lines:
        match = re.fullmatch(r"'[^']+' (?:does not depend on any axioms|depends on axioms: \[([^\]]*)\])", line)
        require(match and (not match[1] or set(match[1].split(", ")) <= AXIOMS),
                f"{name}: unexpected axiom report {line}")


def check_report_parser():
    # A real, wrapped #check and the two subsequent #print axioms commands.
    text = ("Interval.Rotor.SixShortOdd.exactOpening {a : Nat} (low : 15 ≤ a) (par : a % 2 = 1) (x : Nat) :\n"
            "  JournalSix.opening a 6 x ↔ x = 11 * a - 8\n"
            "'Interval.Rotor.SixShortOdd.recurrence' depends on axioms: [propext, Classical.choice, Quot.sound]\n"
            "'Interval.Rotor.SixShortOdd.exactOpening' depends on axioms: [propext, Classical.choice, Quot.sound]\n")
    name = "TinySixShortOddRule"
    check_reports(text, 2, name)
    for bad in (text.replace("11 * a - 8", "11 * a - 7"), text.split("\n", 2)[2],
                text.replace("propext", "admitted", 1), text + "extra message\n"):
        try:
            check_reports(bad, 2, name)
        except ValueError:
            continue
        raise ValueError("accepted a changed compiler report")


def compile_one(cmd, formal, objects, logs, name, row, heavy):
    src = formal / (name + ".lean")
    obj = objects / (name + ".olean")
    require(not obj.exists(), f"{name}: existing object")
    require(file_hash(src) == row["sha256"], f"{name}: changed source")
    start = time.monotonic()
    # The hosted Linux compiler has a higher resident baseline than on Windows.
    # Its two light slots together have the same ceiling as one serial audit.
    limit = (12288 if heavy else 6144) if sys.platform == "linux" else (6144 if heavy else 3072)
    text = run([*cmd, f"-M{limit}", "-R", formal, "-o", obj.name, src], objects,
               logs / (name + ".log"))
    check_reports(text, row["reports"], name)
    require(obj.is_file() and not obj.is_symlink(), f"{name}: missing object")
    require(file_hash(src) == row["sha256"], f"{name}: source changed during compilation")
    return file_hash(obj), obj.stat().st_size, time.monotonic()-start


def next_order(deps):
    # Prefer ready modules with a longer chain of dependent modules.
    height = dict.fromkeys(deps, 1)
    for n in reversed(list(TopologicalSorter(deps).static_order())):
        for d in deps[n]:
            height[d] = max(height[d], height[n] + 1)
    return height


# These reductions can use much more memory than their short source and
# import lists suggest. The wide tables shift entire transition integers.
LARGE_REDUCTIONS = {
    *(f"CFanStep{i}" for i in (18, 19, 29, 30, 31, 40, 41)),
    *(f"WCapeT{i}" for a in (5, 35, 65, 89, 113, 142, 172, 198, 223)
      for i in range(a, a + 4)),
    *(f"WCrestT{i}" for i in (2, 16, 30, 42, 53, 66, 80, 93, 105)),
    "WCapeV26g0", "WCrestV24g0", "WPeakT245",
    "Eight29Proof148", "TinyFiveSevenV0403S1", "TinyNineV0403S4", "TinyNineV0607S5",
    "WeftDomain01", "TinySixShortOddRun19", "Narrow", "StrandWeave",
    "CFanFlagC", "CFanFlagD", "EightQuietRearFirst", "EightQuietRearLater",
    "EightHeadRiverEast1", "EightHeadRiverEast2", "EightHeadRiverWest1",
    "EightHeadRiverWest2", "WBaySort", "WPeakSort", "CCoveSort",
}


def heavy_module(pins, deps, sizes, n):
    # Repeated kernel reductions on a single large integer can dominate
    # source and import sizes. CCoveStep23 exhausted 6 GiB on Linux.
    if n.startswith("CCoveStep") or n in LARGE_REDUCTIONS or pins[n]["bytes"] > MIB:
        return True
    imported = sum(sizes[d] for d in closure(deps, deps[n]))
    return imported > 512*MIB


def headroom(info=Path("/proc/meminfo"), cgroup=Path("/sys/fs/cgroup")):
    """Avoid launching another Linux compiler under memory pressure."""
    if info.is_file():
        for line in info.read_text().splitlines():
            if line.startswith("MemAvailable:") and int(line.split()[1]) < 6*1024*1024:
                return False
    limit, used = cgroup / "memory.max", cgroup / "memory.current"
    if limit.is_file() and used.is_file():
        ceiling = limit.read_text().strip()
        if ceiling != "max":
            return int(ceiling) - int(used.read_text()) >= 6144*MIB
    return True


def build(cmd, formal, objects, out, pins, jobs, *, restored=None):
    deps = graph(pins)
    height = next_order(deps)
    hashes = dict(restored or {})
    if hashes:
        require(hashes.keys() <= pins.keys() and closure(deps, hashes) == hashes.keys(),
                "restored modules are not closed under imports")
        verify_build(formal, objects, {n: pins[n] for n in hashes}, hashes)
    # Only the ready queue omits the completed groups. Heavy modules must
    # still be charged for the full transitive size of their imports.
    pending = {n: [d for d in parents if d not in hashes]
               for n, parents in deps.items() if n not in hashes}
    sorter = TopologicalSorter(pending)
    sorter.prepare()
    light, heavy, active, retry = [], [], {}, []
    sizes = {n: (objects / (n + ".olean")).stat().st_size for n in hashes}
    logs = out / "compile"
    logs.mkdir()
    started = time.monotonic()
    proof_count = sum(pins[n]["reports"] for n in hashes)
    if hashes:
        print(f"Verified {len(hashes)} previously built modules. Building {len(pending)} here.", flush=True)
    with ThreadPoolExecutor(max_workers=jobs) as pool:
        while sorter.is_active():
            for n in sorter.get_ready():
                queue = heavy if heavy_module(pins, deps, sizes, n) else light
                heapq.heappush(queue, (-height[n], n))
            while (light or heavy or retry) and len(active) < jobs:
                if active and (retry or any(is_heavy for _, is_heavy in active.values())
                               or not light or not headroom()):
                    break
                if retry:
                    n, single = retry.pop(), True
                else:
                    single = bool(heavy and not active and (not light or heavy[0] < light[0]))
                    _, n = heapq.heappop(heavy if single else light)
                future = pool.submit(compile_one, cmd, formal, objects, logs, n, pins[n], single)
                active[future] = (n, single)
            require(active, "dependency scheduler stalled")
            done, _ = wait(active, return_when=FIRST_COMPLETED)
            for future in done:
                n, single = active.pop(future)
                try:
                    hashes[n], sizes[n], seconds = future.result()
                except KernelMemoryLimit:
                    # Never mark a failed module done or import any of its output.
                    # One fresh exclusive process must pass every ordinary check.
                    failure = logs / (n + ".log")
                    if sys.platform != "linux" or single or any(objects.glob(n + ".olean*")):
                        failure.rename(logs / (n + ".terminal.memory.log"))
                        raise
                    failure.rename(logs / (n + ".memory.log"))
                    print(f"{n} reached the light memory limit. Rebuilding alone.", flush=True)
                    retry.append(n)
                    # Identical direct imports become ready together. Move the
                    # unscheduled siblings to the exclusive queue as well.
                    if deps[n]:
                        same = [e for e in light if set(deps[e[1]]) == set(deps[n])]
                        if same:
                            light = list(set(light) - set(same))
                            heapq.heapify(light)
                            for entry in same:
                                heapq.heappush(heavy, entry)
                    continue
                proof_count += pins[n]["reports"]
                sorter.done(n)
                mode = "alone" if single else "light"
                print(f"{len(hashes)}/{len(pins)} {n} {seconds:.3f}s {mode} {sizes[n]} bytes",
                      flush=True)
                if len(hashes) % 100 == 0 and os.environ.get("GITHUB_ACTIONS") == "true":
                    from ci_groups import resources
                    resources(out)
    require(hashes.keys() == pins.keys(), "incomplete build")
    (out / "objects.json").write_text(json.dumps(hashes, sort_keys=True, indent=2) + "\n",
                                      encoding="utf-8")
    print(f"Compiled {len(pending)} modules in {time.monotonic()-started:.1f}s, totals "
          f"{sum(sizes.values())} object bytes, {proof_count} axiom reports", flush=True)
    return hashes


def verify_build(formal, objects, pins, hashes):
    require(hashes.keys() == pins.keys(), "object manifest differs")
    require(set(objects.rglob("*.olean")) == {objects / (n + ".olean") for n in pins},
            "object set differs")
    for n in pins:
        require(file_hash(formal / (n + ".lean")) == pins[n]["sha256"], f"{n}: changed input")
        require(file_hash(objects / (n + ".olean")) == hashes[n], f"{n}: changed object")
