"""Read the Linux replay ledgers and recheck the transcripts without running Lean.

Use the script in the trusted candidate checkout. Keep the hosted referee
receipt unchanged. The archive audit binds it to a ZIP, revision and attempt.
"""
from collections import defaultdict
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
import union_audit
from buildproof import require

HEADER = "PASS 414 modules, 62 direct Mathlib imports, 29 contracts and 83 named alterations"
FINITES = ["PASS display 15 output lines", "PASS fixtures 24 output lines"]
PROBE = "PASS 62 upstream imports in one environment, no earlier proof objects"
FLAGS = ["-j1", "-DElab.async=false", "-M6144", "-DwarningAsError=true"]
CACHE = "73aa227200cb26cc9f937cc417ef9652a71224f0b9f586555b10430752136e2f"
END = [
    "REJECT LatinCutoff.fixed_ray -> LatinSelect.RestrictionRate | conditional shortcut | restored neighbor passed",
    "REJECT LatinCutoff.fixed_ray -> LatinSelect.CopyRate | unexpected rate input for LatinCutoff.fixed_ray | restored neighbor passed",
    "REJECT LatinRound.producer -> LatinGrowth.Stage | producer depends on a consumer | restored neighbor passed",
    "PASS 11 malformed evidence controls",
]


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
    require(targets == (" ".join(doc["external"]) + "\n").encode(), "wrong cache targets")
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
    lean, *flags = compiler["command"]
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
    rows = ledger(out / "build.jsonl", receipt["compiled"], 414)
    result = {}
    for name, row in zip(doc["order"], rows, strict=True):
        file = name + ".olean"
        deps = {n: result[n + ".olean"] for n in doc["imports"][name] if n in doc["proof"]}
        cmd = [lean, *FLAGS, *t.AUDIT, "--root=" + str(formal), "-o", str(objects / file),
               str(formal / (name + ".lean"))]
        require(row["module"] == name and row["source"] == doc["proof"][name] and row["deps"] == deps
                and row["cmd"] == cmd and row["setup"] is None and row["log"] == sha256(b"").hexdigest(),
                f"wrong build step {name}")
        artifacts = {file} | (t.SIDECARS if name == "FiniteHall" else set())
        require(row["objects"].keys() == artifacts
                and all(re.fullmatch("[0-9a-f]{64}", d) for d in row["objects"].values()),
                f"wrong module artifacts for {name}")
        elapsed(row["elapsed"])
        result.update(row["objects"])
    read(out / "objects.json", receipt["objects"])
    require(len(result) == 418 and document(out / "objects.json") == result, "wrong object ledger")


def check_referee(folder, receipt, revision, doc, claims):
    text = read(folder / "proof/referee.log", receipt["referee"]).decode()
    evidence.check_reader(text, doc, claims)
    reports = []
    for i, r in enumerate(claims):
        for target in (r["theorem"], "LemmaPublicationGateExpected" + str(i)):
            reports.append(f"{r['id']} | {target} | axioms: Classical.choice, Quot.sound, propext")
    raw = lines(folder / "referee-audit.txt")
    require(len(raw) == 891 and raw[0] == "REFEREE_REVISION " + revision
            and raw[-59:-1] == reports and text == "\n".join([*reports, *raw]) + "\n",
            "referee log differs from the hosted revision or statement reports")
    return [*reports, *raw]


def check_tests(out, receipt, doc, records, claims, lean, reader):
    rows = ledger(out / "tests.jsonl", receipt["tests"], 99)
    names = sorted(doc["proof"])
    generated = union_audit.generate(names)
    logs, labels, expected = {}, defaultdict(set), []
    order = ["joint/Closure", "joint/Declarations", *records["order"]]
    for i, (key, row) in enumerate(zip(order, rows, strict=True), 1):
        view, script = key.split("/")
        file = script + ".lean"
        spec = records["tasks"].get(key)
        if i <= 2:
            source = sha256(generated[file].encode()).hexdigest()
            flags, errors = FLAGS + t.AUDIT, 0
        else:
            source, errors = spec["sha"], spec["errors"]
            flags = ["-M6144" if f.startswith("-M") else f for f in spec["flags"]]
        rc = int(errors > 0)
        require(row["name"] == key and row["source"] == source and row["cmd"] == [lean, *flags, file]
                and row["setup"] is None and type(row["rc"]) is int and row["rc"] == rc,
                f"wrong test invocation {key}")
        log = read(out / "checks" / (key + ".log"), row["output"]).decode()
        logs[key] = log
        expected.append(f"TEST {i} {key}")
        seconds = elapsed(row["elapsed"])
        if i == 2:
            summary = union_audit.verify(names, logs["joint/Closure"], logs["joint/Declarations"])
            require(summary == receipt["summary"], "wrong kernel summary")
            expected.append("PASS combined imports and kernel audit 4405 4380")
        elif i > 2:
            markers = lines(out / "checks" / view / "direct.txt") if "direct" in spec else None
            labels[view] |= evidence.check_log(key, spec, log, rc, markers)
            expected.append(f"PASS {key} {errors} diagnostics {seconds} seconds")
    # Recompute coverage, routes and all adverse controls from the saved logs.
    diagnostic = StringIO()
    with redirect_stdout(diagnostic):
        counts, links = checks.inspect(records, logs, labels, doc, logs["joint/Closure"], claims, reader)
    require(diagnostic.getvalue().splitlines() == END, "missing forbidden-edge or restoration tests")
    require(counts == receipt["labels"] and json.loads(json.dumps(links)) == receipt["routes"],
            "wrong label or route coverage")
    return [*expected, *END]


def inspect(folder, revision, tag):
    data = replay.read_checked()
    doc, _ = t.inventory()
    records, claims = checks.contracts(doc)
    prefix, packages = check_prefix(folder, doc, data["physical"])
    out = folder / "proof"
    receipt = document(out / "receipt.json")
    digest = t.digest(out / "receipt.json")
    require(receipt["driver"] == t.digest(FORMAL / "replay.py") and receipt["inputs"] == replay.MAP_HASH
            and receipt["physical"] == data["physical"], "wrong replay driver or inputs")
    for name, h in data["physical"].items():
        read(out / (name + ".log"), h)
    paths = compiler_paths(out, packages, tag)
    check_build(out, receipt, doc, paths)
    referee = check_referee(folder, receipt, revision, doc, claims)
    tests = check_tests(out, receipt, doc, records, claims, paths[0], "\n".join(referee) + "\n")
    transcript = lines(folder / "lean-replay.log")
    n = len(prefix) + len(doc["order"])
    require(len(transcript) > n and re.fullmatch(r"COMPILED 414 modules, 418 artifacts, [0-9]+(?:\.[0-9]+)? seconds",
                                                transcript[n]), "missing compiler finish")
    expected = [*prefix, *(f"BUILD {i} 414 {m}" for i, m in enumerate(doc["order"], 1)),
                transcript[n], *FINITES, *referee, *tests,
                f"PASS Latin cutoff replay {digest} {elapsed(receipt['elapsed'])}"]
    if transcript != expected:
        first = next((i for i, (x, y) in enumerate(zip(expected, transcript), 1) if x != y),
                     min(len(expected), len(transcript)) + 1)
        raise ValueError(f"unexpected or truncated replay transcript at line {first}")
    metrics = lines(folder / "lean-resources.txt")
    keys = ["wall_seconds", "user_cpu_seconds", "system_cpu_seconds", "peak_rss_kib"]
    require(len(metrics) == 4 and all(re.fullmatch(key + r"=\d+(?:\.\d+)?", val)
                                     for key, val in zip(keys, metrics)), "missing resource report")
    return dict(modules=414, artifacts=418, kernel_declarations=4405, distinct_names=4380,
                exact_contracts=29, named_alterations=83, programs=99, expected_diagnostics=814,
                replay_receipt_sha256=digest, referee_sha256=t.digest(folder / "referee-audit.txt"),
                replay_log_sha256=t.digest(folder / "lean-replay.log"),
                resources_sha256=t.digest(folder / "lean-resources.txt"))


if __name__ == "__main__":
    if len(sys.argv) != 3 or sys.argv[1] != "--early":
        raise SystemExit("usage: hosted_replay.py --early RUNNER_TEMP")
    inputs = replay.read_checked()
    check_prefix(Path(sys.argv[2]), t.inventory()[0], inputs["physical"])
    print("PASS cache, preflight, all imports and both finite controls")
