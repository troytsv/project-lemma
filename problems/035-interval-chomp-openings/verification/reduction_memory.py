"""Linux memory measurements only. No objects or proof receipts leave the job."""
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import time

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "formal"))
from proof_inputs import prepare, check_source, closure, graph, require, file_hash
from proof_build import compiler, build, verify_build, check_reports


FAILURE = "(kernel) excessive memory consumption detected"
CASES = ("WCapeT142", "WCrestT97", "CCoveStep23", "WCapeT27",
         "WCapeT5", "WCrestT66", "WPeakT176", "WBayT53")
MAPPING = {"MALLOC_MMAP_THRESHOLD_": "32768"}
ARENA = {"MALLOC_ARENA_MAX": "1"}
MODES = {"original": {}, "arena": ARENA, "mapping": MAPPING,
         "both": {**ARENA, **MAPPING}, "sync": ARENA}


def segments(name, data):
    """Separate contiguous groups of complete 1,600-position reductions."""
    lengths = {"WCapeT142": 9, "WCrestT97": 2}
    rows = data.splitlines(keepends=True)
    require(len(rows) == 5 + 12 * lengths[name] + 2, "unexpected proof layout")
    require(all(r.startswith(b"import ") for r in rows[:2]) and
            rows[4].startswith(b"namespace ") and rows[-2].startswith(b"#print axioms ")
            and rows[-1] == rows[4].replace(b"namespace ", b"end "), "bad boundary")
    original = rows[5:-2]
    joined, parts = [], []
    for i in range(6):
        width = 2 * lengths[name]
        body = original[i*width:(i+1)*width]
        for k in (0, 1):
            target = body[(k+1)*lengths[name]-1]
            first = 76800 if name == "WCrestT97" else 0
            left = first + (2*i+k)*1600
            require(target.startswith(b"theorem ") and
                    f" {left} {left+1600} :=".encode() in target, "incomplete interval")
        joined.extend(body)
        stem = name if i == 5 else name + "Cut" + str(i+1)
        imports = rows[:2] if i == 0 else [f"import {parts[-1][0]}\n".encode()]
        parts.append((stem, b"".join(imports + rows[2:5] + body + rows[-2 if i == 5 else -1:])))
    require(joined == original and len(set(n for n, _ in parts)) == 6, "changed bodies")
    return parts


def measure(cmd, source, folder, parents, limit, mode, report):
    stem = source.stem
    env = os.environ.copy()
    for key in ("MALLOC_ARENA_MAX", "MALLOC_MMAP_THRESHOLD_", "GLIBC_TUNABLES"):
        env.pop(key, None)
    env.update(MODES[mode])
    env["LEAN_PATH"] = os.pathsep.join(map(str, (folder, parents)))
    obj = folder / (stem + ".olean")
    flags = ["-DElab.async=false"] if mode == "sync" else []
    args = cmd + flags + [f"-M{limit}", "-R", source.parent, "-o", obj.name, source]
    require(not obj.exists() and not (parents / obj.name).exists(), "existing output")
    log = folder / (stem + ".log")
    high = {key: 0 for key in ("Threads", "RssAnon", "RssFile", "VmHWM", "VmSwap")}
    start = time.monotonic()
    with log.open("xb") as output:
        proc = subprocess.Popen(args, env=env, cwd=folder, stdout=output, stderr=subprocess.STDOUT)
        stat = Path(f"/proc/{proc.pid}/status")
        while proc.poll() is None:
            if time.monotonic() - start > 240:
                proc.kill()
                proc.wait()
                raise RuntimeError("single compiler timeout")
            try:
                info = stat.read_text()
            except (FileNotFoundError, ProcessLookupError):
                continue
            for key, value in re.findall(r"^(Threads|RssAnon|RssFile|VmHWM|VmSwap):\s+(\d+)", info, re.M):
                high[key] = max(high[key], int(value))
            time.sleep(0.15)
    text = log.read_text(encoding="utf-8")
    passed = proc.returncode == 0
    if passed:
        check_reports(text, source.read_bytes().count(b"#print axioms"), stem)
        require(obj.is_file() and obj.stat().st_size, "missing object")
    else:
        require(proc.returncode == 1 and FAILURE in text and not obj.exists(), text[:400])
    row = dict(name=stem, sample=folder.name, mode=mode, limit=limit, passed=passed,
               seconds=round(time.monotonic()-start, 3), sha256=file_hash(source),
               object_sha256=file_hash(obj) if passed else None, maxima=high)
    encoded = json.dumps(row, sort_keys=True)
    print(encoded, flush=True)
    with report.open("a", encoding="utf-8") as handle:
        handle.write(encoded + "\n")
    return row


def main(lean, out):
    require(sys.platform == "linux", "run on Linux")
    out.mkdir()
    case_dir = out / "tests"
    case_dir.mkdir()
    report = out / "observations.jsonl"
    formal, pins = prepare(out)
    deps = graph(pins)
    names = closure(deps, CASES) - set(CASES)
    inputs = {k: pins[k] for k in names}
    objects = out / "parents"
    objects.mkdir()
    cmd = compiler(lean, objects, pins)
    hashes = build(cmd, formal, objects, out, inputs, 2)
    verify_build(formal, objects, inputs, hashes)
    for n in CASES:
        check_source(n, (formal / (n + ".lean")).read_bytes(), pins[n])

    def single(n, limit, mode):
        folder = case_dir / f"{n}-{mode}-{limit}"
        folder.mkdir()
        return measure(cmd, formal / (n + ".lean"), folder, objects, limit, mode, report)

    def chain(n):
        folder = case_dir / ("split-" + n)
        folder.mkdir()
        for stem, data in segments(n, (formal / (n + ".lean")).read_bytes()):
            src = folder / (stem + ".lean")
            src.write_bytes(data)
            if not measure(cmd, src, folder, objects, 12288, "original", report)["passed"]:
                return False
        return True

    baseline = single(CASES[0], 12288, "original")
    results = [single(CASES[0], 12288, m) for m in ("arena", "mapping", "both", "sync")]
    split_ok = [chain(n) for n in CASES[:2]]
    viable = [r for r in results if r["passed"] and r["maxima"]["VmHWM"] and
              r["maxima"]["VmHWM"] < 9 * 1024 * 1024]
    print("Original completed", baseline["passed"], "complete chains", split_ok)
    if viable:
        best = min(viable, key=lambda r: (r["seconds"], r["maxima"]["VmHWM"]))
        for n in CASES[1:]:
            limit = 6144 if n in ("WCrestT97", "WCapeT27", "WPeakT176", "WBayT53") else 12288
            single(n, limit, best["mode"])
    verify_build(formal, objects, inputs, hashes)
    print("Measurement complete. No theorem or release verdict.")


if __name__ == "__main__":
    main(sys.argv[1], Path(sys.argv[2]).resolve())
