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

TAG = "reflected-transversals-v1.0.0"
HEADER = "PASS 88 modules, 19 direct Mathlib imports, 29 contracts and 32 changes including three direct rejections"
FINITE = "PASS examples 8 output lines"
PROBE = "PASS 19 upstream imports in one environment, no earlier proof objects"
FLAGS = ["-j1", "-DElab.async=false", "-M6144", "-DwarningAsError=true"]
CACHE = "1100f7ae96418fde061c10fc7d0737aa6bc09a6305a24f2e260c1ff0655ad24c"
END = [
    "PASS joint kernel audit 803 803 683 1215 0",
    "PASS 29 exact originals, 29 kernel rejections and three direct rejections",
    "PASS malformed evidence controls",
]
PROGRAMS = checks.TASKS
EMPTY = sha256(b"").hexdigest()
_UNPINNED = object()  # An explicit JSON null is never a digest.


def unique(pairs):
    obj = dict(pairs)
    require(len(obj) == len(pairs), "repeated JSON key")
    return obj


def read(path, expected=_UNPINNED):
    require(path.is_file() and not path.is_symlink(), f"missing or linked {path}")
    data = path.read_bytes()
    if expected is not _UNPINNED:
        require(sha256(data).hexdigest() == expected, f"digest mismatch for {path.name}")
    return data


def lines(path, expected=_UNPINNED):
    data = read(path, expected)
    require(data.endswith(b"\n") and b"\r" not in data, f"truncated or non-Linux text in {path.name}")
    return data.decode().split("\n")[:-1]


def document(path, expected=_UNPINNED):
    return json.loads(read(path, expected), object_pairs_hook=unique)


def elapsed(value):
    require(type(value) in (float, int) and 0 <= value < 86400, "invalid elapsed time")
    return str(value)


def check_prefix(folder, doc, physical):
    targets = read(folder / "cache-modules.txt", CACHE)
    cached = doc["external"]
    require(len(cached) == 19 and all(x.startswith("Mathlib.") for x in cached)
            and targets == (" ".join(cached) + "\n").encode(), "wrong cache targets")
    require(physical.keys() == {"examples"}, "wrong physical controls")
    examples = lines(folder / "imports/examples.log", physical["examples"])
    require(len(examples) == 8, "wrong number of example results")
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
    require(lines(folder / "probe.log") == [*common, PROBE, FINITE], "incomplete import probe")
    return common, sorted(p["name"] for p in packages), examples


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
    rows = [json.loads(line, object_pairs_hook=unique) for line in lines(path, digest)]
    require(len(rows) == size, f"incomplete {path.name}")
    return rows


def check_build(out, receipt, doc, paths):
    lean, objects, formal = paths
    rows = ledger(out / "build.jsonl", receipt["compiled"], 88)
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
    require(len(result) == 108 and document(out / "objects.json", receipt["objects"]) == result,
            "wrong object ledger")


def check_referee(folder, receipt, revision, doc, claims):
    text = read(folder / "proof/referee.log", receipt["referee"]).decode()
    evidence.check_reader(text, doc, claims)
    reports = lines(FORMAL / "reports.txt")
    raw = lines(folder / "referee-audit.txt")
    require(len(reports) == 58 and len(raw) == 239 and raw[0] == "REFEREE_REVISION " + revision
            and raw[-59:-1] == reports and text == "\n".join([*reports, *raw]) + "\n",
            "referee log differs from the hosted revision or statement reports")
    return [*reports, *raw]


def check_tests(out, receipt, doc, records, claims, lean, reader):
    rows = ledger(out / "tests.jsonl", receipt["tests"], len(PROGRAMS))
    require(len(PROGRAMS) == len(set(PROGRAMS)) == 14 and records["order"] == PROGRAMS
            and PROGRAMS[-3:] == list(checks.NEGATIVE) ==
            ["reader/WrongCoefficient", "reader/WrongSize", "reader/WrongComplement"],
            "unexpected proof checks")
    logs, expected = {}, []
    for i, (key, row) in enumerate(zip(PROGRAMS, rows, strict=True), 1):
        file = key.split("/")[1] + ".lean"
        spec = records["tasks"][key]
        rc = int(key in checks.NEGATIVE)
        require(row.keys() == {"name", "source", "cmd", "setup", "rc", "output", "elapsed"}
                and row["name"] == key and row["source"] == spec["sha"]
                and row["cmd"] == [lean, *FLAGS, *t.AUDIT, file]
                and row["setup"] is None and type(row["rc"]) is int and row["rc"] == rc,
                f"wrong test invocation {key}")
        data = read(out / "checks" / (key + ".log"), row["output"])
        require(b"\r" not in data and (not data or data.endswith(b"\n")), f"invalid test log {key}")
        logs[key] = data.decode()
        expected.append(f"TEST {i} {key}")
        expected.append(f"PASS {key} {rc} diagnostics {elapsed(row['elapsed'])} seconds")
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
    finish = re.fullmatch(r"COMPILED 88 modules, 108 artifacts, (\d+(?:\.\d+)?) seconds", transcript[n])
    require(finish and 0 < float(finish[1]) <= float(seconds) + 0.01, "missing compiler finish")
    expected = [*prefix, *(f"BUILD {i} 88 {m}" for i, m in enumerate(order, 1)),
                transcript[n], FINITE, *referee, *tests, f"PASS reflected-transversals replay {digest} {seconds}"]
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
    require(tag == TAG and re.fullmatch("[0-9a-f]{40}", revision), "wrong tag or revision")
    data = replay.read_checked()
    doc, _ = t.inventory()
    records, claims = checks.contracts(doc)
    prefix, packages, examples = check_prefix(folder, doc, data["physical"])
    out = folder / "proof"
    receipt = document(out / "receipt.json")
    digest = t.digest(out / "receipt.json")
    require(receipt.keys() == {"compiled", "objects", "tests", "referee", "labels", "routes", "summary",
                               "physical", "changes", "driver", "inputs", "elapsed"}, "wrong receipt fields")
    changes = receipt["changes"]
    require(changes == {"kernel": 29, "direct": 3} and all(type(v) is int for v in changes.values()),
            "wrong change inventory")
    require(receipt["driver"] == t.digest(FORMAL / "replay.py") and receipt["inputs"] == replay.MAP_HASH
            and receipt["physical"] == data["physical"], "wrong replay driver or inputs")
    require(lines(out / "examples.log", receipt["physical"]["examples"]) == examples,
            "changed physical checks")
    paths = compiler_paths(out, packages, tag)
    check_build(out, receipt, doc, paths)
    referee = check_referee(folder, receipt, revision, doc, claims)
    tests = check_tests(out, receipt, doc, records, claims, paths[0], "\n".join(referee) + "\n")
    check_transcript(folder, prefix, doc["order"], referee, tests, digest, elapsed(receipt["elapsed"]))
    return dict(modules=88, artifacts=108, kernel_declarations=803, distinct_names=803,
                exact_contracts=29, changes=changes, programs=14,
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
    print("PASS cache, preflight, 19 imports and finite examples")
