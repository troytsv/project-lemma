"""Fresh, import-ordered compilation. Each Lean process builds exactly one module."""
from concurrent.futures import ThreadPoolExecutor, wait, FIRST_COMPLETED
from graphlib import TopologicalSorter
import heapq
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import time

from proof_inputs import closure, file_hash, graph, require


MIB = 2**20
LEAN_COMMIT = "611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9"
FLAGS = ["-j1", "-DwarningAsError=true"]
AXIOMS = {"propext", "Classical.choice", "Quot.sound"}


def run(args, cwd, log, expected=0):
    job = subprocess.run(args, cwd=cwd, stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                         timeout=1800)
    log.write_bytes(job.stdout)
    text = job.stdout.decode("utf-8").replace("\r\n", "\n")
    require(job.returncode == expected,
            f"{log.name}: exit {job.returncode}, expected {expected}\n{text[-4000:]}")
    return text


def compiler(lean, objects, pins):
    exe = shutil.which(lean)
    require(exe, "Supply --lean or put Lean 4.36.0 on PATH.")
    os.environ.update(LEAN_PATH=str(objects), LEAN_NUM_THREADS="1", PYTHONUTF8="1")
    for key in ("LEAN_SRC_PATH", "LEAN_SYSROOT", "LAKE_HOME"):
        os.environ.pop(key, None)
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
    require(len(lines) == count, f"{name}: unexpected compiler output\n{text[-1500:]}")
    for line in lines:
        match = re.fullmatch(r"'[^']+' (?:does not depend on any axioms|depends on axioms: \[([^\]]*)\])", line)
        require(match and (not match[1] or set(match[1].split(", ")) <= AXIOMS),
                f"{name}: unexpected axiom report {line}")


def compile_one(cmd, formal, objects, logs, name, row, heavy):
    src = formal / (name + ".lean")
    obj = objects / (name + ".olean")
    require(not obj.exists(), f"{name}: existing object")
    require(file_hash(src) == row["sha256"], f"{name}: changed source")
    start = time.monotonic()
    limit = 6144 if heavy else 3072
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


def heavy_module(pins, deps, sizes, n):
    if pins[n]["bytes"] > MIB:
        return True
    imported = sum(sizes[d] for d in closure(deps, deps[n]))
    return imported > 512*MIB


def headroom():
    """Avoid launching another Linux compiler under memory pressure."""
    info = Path("/proc/meminfo")
    if not info.exists():
        return True
    for line in info.read_text().splitlines():
        if line.startswith("MemAvailable:"):
            return int(line.split()[1]) >= 4*1024*1024
    return True


def build(cmd, formal, objects, out, pins, jobs):
    deps = graph(pins)
    height = next_order(deps)
    sorter = TopologicalSorter(deps)
    sorter.prepare()
    light, heavy, active = [], [], {}
    sizes, hashes = {}, {}
    logs = out / "compile"
    logs.mkdir()
    started = time.monotonic()
    proof_count = 0
    with ThreadPoolExecutor(max_workers=jobs) as pool:
        while sorter.is_active():
            for n in sorter.get_ready():
                queue = heavy if heavy_module(pins, deps, sizes, n) else light
                heapq.heappush(queue, (-height[n], n))
            while (light or heavy) and len(active) < jobs:
                if active and (any(is_heavy for _, is_heavy in active.values()) or
                               not light or not headroom()):
                    break
                single = bool(heavy and not active and (not light or heavy[0] < light[0]))
                _, n = heapq.heappop(heavy if single else light)
                future = pool.submit(compile_one, cmd, formal, objects, logs, n, pins[n], single)
                active[future] = (n, single)
            require(active, "dependency scheduler stalled")
            done, _ = wait(active, return_when=FIRST_COMPLETED)
            for future in done:
                n, single = active.pop(future)
                hashes[n], sizes[n], seconds = future.result()
                proof_count += pins[n]["reports"]
                sorter.done(n)
                mode = "alone" if single else "light"
                print(f"{len(hashes)}/{len(pins)} {n} {seconds:.3f}s {mode} {sizes[n]} bytes",
                      flush=True)
    require(hashes.keys() == pins.keys(), "incomplete build")
    (out / "objects.json").write_text(json.dumps(hashes, sort_keys=True, indent=2) + "\n",
                                      encoding="utf-8")
    print(f"Compiled {len(pins)} modules in {time.monotonic()-started:.1f}s, "
          f"{sum(sizes.values())} object bytes, {proof_count} axiom reports", flush=True)
    return hashes


def verify_build(formal, objects, pins, hashes):
    require(hashes.keys() == pins.keys(), "object manifest differs")
    require(set(objects.rglob("*.olean")) == {objects / (n + ".olean") for n in pins},
            "object set differs")
    for n in pins:
        require(file_hash(formal / (n + ".lean")) == pins[n]["sha256"], f"{n}: changed input")
        require(file_hash(objects / (n + ".olean")) == hashes[n], f"{n}: changed object")
