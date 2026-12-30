"""Read the Linux replay ledgers and recheck the transcripts without running Lean.

Use the script in the trusted candidate checkout. Keep the hosted referee
receipt unchanged. The archive audit binds it to a ZIP, revision and attempt.
"""
from contextlib import redirect_stdout
from hashlib import sha256
from io import StringIO
import json
from pathlib import Path, PurePosixPath
import re
import sys

PROBLEM = Path(__file__).resolve().parents[1]
FORMAL = PROBLEM / "formal"
sys.path.insert(0, str(FORMAL))
import buildproof as t
import checks
import evidence
import replay
from buildproof import require

HEADER = "PASS 91 modules, 19 direct Mathlib imports, 39 contracts and 149 changes including repeats"
FINITES = ["PASS physical 5 output lines", "PASS comparisons 20 output lines"]
PROBE = "PASS 19 upstream imports in one environment, no earlier proof objects"
FLAGS = ["-j1", "-DElab.async=false", "-M6144", "-DwarningAsError=true"]
CACHE = "1100f7ae96418fde061c10fc7d0737aa6bc09a6305a24f2e260c1ff0655ad24c"
END = [
    "PASS joint kernel audit 822 822 701 1217 0",
    "PASS 39 exact originals, 149 changes including repeats: 129 kernel, 5 refuted, 15 structural",
    "PASS malformed evidence controls",
]
PROGRAMS = checks.TASKS
EMPTY = sha256(b"").hexdigest()


def unique(pairs):
    obj = dict(pairs)
    require(len(obj) == len(pairs), "repeated JSON key")
    return obj


def read(path, expected=None):
    require(path.is_file() and not path.is_symlink(), f"missing or linked {path}")
    data = path.read_bytes()
    if expected is not None:
        require(sha256(data).hexdigest() == expected, f"digest mismatch for {path.name}")
    return data


def lines(path):
    data = read(path)
    require(data.endswith(b"\n") and b"\r" not in data, f"truncated or non-Linux text in {path.name}")
    return data.decode().split("\n")[:-1]


def document(path):
    return json.loads(read(path), object_pairs_hook=unique)


def elapsed(value):
    require(type(value) in (float, int) and 0 <= value < 86400, "invalid elapsed time")
    return str(value)


def check_prefix(folder, doc, physical):
    targets = read(folder / "cache-modules.txt", CACHE)
    cached = doc["external"]
    require(len(cached) == 19 and all(x.startswith("Mathlib.") for x in cached)
            and targets == (" ".join(cached) + "\n").encode(), "wrong cache targets")
    require(set(physical) == {"physical", "comparisons"}, "wrong physical controls")
    read(folder / "imports/imports.log", EMPTY)
    packages = document(FORMAL / "lake-manifest.json")["packages"]
    upstream = sorted("Upstream " + p["name"] + " " + p["rev"] for p in packages)
    require(len(upstream) == 9, "wrong package inventory")
    prefix = lines(folder / "preflight.log")
    require(len(prefix) == 12 and prefix[0] == HEADER and prefix[2:-1] == upstream
            and prefix[-1] == "PASS compiler and libraries", "incomplete preflight")
    require(re.fullmatch(r"Lean \(version 4\.36\.0, x86_64-(?:[a-z0-9_]+-)*linux(?:-[a-z0-9_]+)*, commit "
                         + t.TOOLCHAIN + r", Release\)", prefix[1]), "wrong Lean version")
    common = prefix[:-1]
    require(lines(folder / "probe.log") == [*common, PROBE, *FINITES], "incomplete import probe")
    for name, digest in physical.items():
        read(folder / "imports" / (name + ".log"), digest)
    return common, [p["name"] for p in sorted(packages, key=lambda p: p["name"])]


def compiler_paths(out, packages, tag):
    compiler = document(out / "compiler.json")
    require(compiler.keys() == {"command", "path", "source_map", "supplement"}, "wrong compiler record")
    lean, *flags = compiler["command"]
    require(t.AUDIT == ["-s65536"], "wrong Lean stack option")
    root = PurePosixPath(lean).parents[2]
    require(root.is_absolute() and ".." not in root.parts and str(root / "lean-4.36.0-linux/bin/lean") == lean
            and flags == FLAGS and compiler["source_map"] == t.SOURCE_MAP
            and compiler["supplement"] == [], "wrong compiler, flags or overlay")
    objects = root / "proof/objects"
    formal = root / "source" / tag / "problems" / PROBLEM.name / "formal"

    def paths(names):
        libs = [formal / ".lake/packages" / p / ".lake/build/lib/lean" for p in names]
        return ":".join(map(str, [objects, *libs]))

    require(compiler["path"] in (paths(packages), paths([p for p in packages if p != "Cli"])),
            "objects or dependencies outside the clean build")
    return lean, objects, formal


def ledger(path, digest, size):
    read(path, digest)
    rows = [json.loads(line, object_pairs_hook=unique) for line in lines(path)]
    require(len(rows) == size, f"incomplete {path.name}")
    return rows


def check_build(out, receipt, doc, paths):
    lean, objects, formal = paths
    rows = ledger(out / "build.jsonl", receipt["compiled"], 91)
    read(out / "statement.log", EMPTY)
    def pieces(module):
        root = module.replace(".", "/")
        suffixes = (".olean", ".olean.server", ".olean.private", ".ir.sig", ".ir")
        return {root + suffix for suffix in (suffixes if module in doc["split"] else suffixes[:1])}

    result = {}
    for name, row in zip(doc["order"], rows, strict=True):
        path = name.replace(".", "/")
        file = path + ".olean"
        deps = {part: result[part] for dep in doc["imports"][name] if dep in doc["proof"]
                for part in pieces(dep)}
        cmd = [lean, *FLAGS, *t.AUDIT, "--root=" + str(formal), "-o", str(objects / file),
               str(formal / (path + ".lean"))]
        require(row.keys() == {"module", "source", "deps", "cmd", "setup", "log", "objects", "elapsed"}
                and row["module"] == name and row["source"] == doc["proof"][name] and row["deps"] == deps
                and row["cmd"] == cmd and row["setup"] is None and row["log"] == EMPTY,
                f"wrong build step {name}")
        require(row["objects"].keys() == pieces(name)
                and all(re.fullmatch("[0-9a-f]{64}", d) for d in row["objects"].values()),
                f"wrong module artifacts for {name}")
        elapsed(row["elapsed"])
        result.update(row["objects"])
    read(out / "objects.json", receipt["objects"])
    require(len(result) == 111 and document(out / "objects.json") == result, "wrong object ledger")


def check_referee(folder, receipt, revision, doc, claims):
    text = read(folder / "proof/referee.log", receipt["referee"]).decode()
    evidence.check_reader(text, doc, claims)
    reports = lines(FORMAL / "reports.txt")
    raw = lines(folder / "referee-audit.txt")
    require(len(reports) == 78 and len(raw) == 265 and raw[0] == "REFEREE_REVISION " + revision
            and raw[-79:-1] == reports and text == "\n".join([*reports, *raw]) + "\n",
            "referee log differs from the hosted revision or statement reports")
    return [*reports, *raw]


def check_tests(out, receipt, doc, records, claims, lean, reader):
    rows = ledger(out / "tests.jsonl", receipt["tests"], len(PROGRAMS))
    require(len(PROGRAMS) == 60 and records["order"] == PROGRAMS, "unexpected proof checks")
    logs, expected = {}, []
    for i, (key, row) in enumerate(zip(PROGRAMS, rows, strict=True), 1):
        file = key.split("/")[1] + ".lean"
        spec = records["tasks"][key]
        require(row.keys() == {"name", "source", "cmd", "setup", "rc", "output", "elapsed"}
                and row["name"] == key and row["source"] == spec["sha"]
                and row["cmd"] == [lean, *FLAGS, *t.AUDIT, file]
                and row["setup"] is None and type(row["rc"]) is int and row["rc"] == 0,
                f"wrong test invocation {key}")
        logs[key] = read(out / "checks" / (key + ".log"), row["output"]).decode()
        expected.append(f"TEST {i} {key}")
        expected.append(f"PASS {key} 0 diagnostics {elapsed(row['elapsed'])} seconds")
    # Replay the inventory, proof dependencies and changed-claim checks from their actual outputs.
    diagnostic = StringIO()
    with redirect_stdout(diagnostic):
        labels, routes, summary = checks.inspect(records, logs, doc, claims, reader)
    require(diagnostic.getvalue().splitlines() == END, "unverified or incomplete proof checks")
    for k, v in (("labels", labels), ("routes", routes), ("summary", summary)):
        require(json.dumps(json.loads(json.dumps(v)), sort_keys=True) == json.dumps(receipt[k], sort_keys=True),
                f"wrong {k} in receipt")
    return [*expected, *END]


def check_transcript(folder, prefix, order, referee, tests, digest, seconds):
    transcript = lines(folder / "lean-replay.log")
    n = len(prefix) + len(order)
    require(len(transcript) > n, "missing compiler finish")
    finish = re.fullmatch(r"COMPILED 91 modules, 111 artifacts, (\d+(?:\.\d+)?) seconds", transcript[n])
    require(finish and 0 < float(finish[1]) <= float(seconds) + 0.01, "missing compiler finish")
    expected = [*prefix, *(f"BUILD {i} 91 {m}" for i, m in enumerate(order, 1)),
                transcript[n], *FINITES, *referee, *tests, f"PASS affine-cover replay {digest} {seconds}"]
    if transcript != expected:
        first = next((i for i, (x, y) in enumerate(zip(expected, transcript), 1) if x != y),
                     min(len(expected), len(transcript)) + 1)
        raise ValueError(f"unexpected or truncated replay transcript at line {first}")
    metrics = lines(folder / "lean-resources.txt")
    keys = ["wall_seconds", "user_cpu_seconds", "system_cpu_seconds", "peak_rss_kib"]
    require(len(metrics) == 4 and all(re.fullmatch(key + r"=\d+(?:\.\d+)?", val)
                                     for key, val in zip(keys, metrics)), "missing resource report")
    # GNU time reports hundredths, while the driver rounds to milliseconds.
    wall = float(metrics[0].split("=")[1])
    require(0 < wall <= 90 * 60 and float(seconds) <= wall + 0.02
            and re.fullmatch(r"peak_rss_kib=[1-9]\d*", metrics[3]), "invalid resource measurements")


def inspect(folder, revision, tag):
    data = replay.read_checked()
    doc, _ = t.inventory()
    records, claims = checks.contracts(doc)
    prefix, packages = check_prefix(folder, doc, data["physical"])
    out = folder / "proof"
    receipt = document(out / "receipt.json")
    digest = t.digest(out / "receipt.json")
    require(receipt.keys() == {"compiled", "objects", "tests", "referee", "labels", "routes", "summary",
                               "physical", "changes", "driver", "inputs", "elapsed"}, "wrong receipt fields")
    require(receipt["changes"] == {"kernel": 129, "refuted": 5, "structural": 15,
                                   "occurrences": 149, "repeats": True}, "wrong change inventory")
    require(receipt["driver"] == t.digest(FORMAL / "replay.py") and receipt["inputs"] == replay.MAP_HASH
            and receipt["physical"] == data["physical"], "wrong replay driver or inputs")
    for name, h in data["physical"].items():
        read(out / (name + ".log"), h)
    paths = compiler_paths(out, packages, tag)
    check_build(out, receipt, doc, paths)
    referee = check_referee(folder, receipt, revision, doc, claims)
    tests = check_tests(out, receipt, doc, records, claims, paths[0], "\n".join(referee) + "\n")
    check_transcript(folder, prefix, doc["order"], referee, tests, digest, elapsed(receipt["elapsed"]))
    return dict(modules=91, artifacts=111, kernel_declarations=822, distinct_names=822,
                exact_contracts=39, changes=receipt["changes"], programs=60,
                compiler_sha256=t.digest(out / "compiler.json"),
                preflight_sha256=t.digest(folder / "preflight.log"),
                probe_sha256=t.digest(folder / "probe.log"),
                replay_receipt_sha256=digest, referee_sha256=t.digest(folder / "referee-audit.txt"),
                replay_log_sha256=t.digest(folder / "lean-replay.log"),
                resources_sha256=t.digest(folder / "lean-resources.txt"))


if __name__ == "__main__":
    if len(sys.argv) != 3 or sys.argv[1] != "--early":
        raise SystemExit("usage: hosted_replay.py --early RUNNER_TEMP")
    inputs = replay.read_checked()
    check_prefix(Path(sys.argv[2]), t.inventory()[0], inputs["physical"])
    print("PASS cache, preflight, 19 imports and both physical controls")
