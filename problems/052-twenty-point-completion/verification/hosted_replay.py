"""Read the Linux proof logs using the checked-out sources. Never execute Lean.

The archive reader supplies the exact source revision and tag. This reader
does not authenticate archives, job identities or publication status.
"""
from hashlib import sha256
import json
from pathlib import Path, PurePosixPath
import re
import sys

PROBLEM = Path(__file__).resolve().parents[1]
FORMAL = PROBLEM / "formal"
sys.path.insert(0, str(FORMAL))
import replay
from buildproof import require
import buildproof as t

TAG = "twenty-point-completion-v1.0.0"
PROBE = "PASS 3 upstream imports in one environment, no earlier proof objects"
FLAGS = ["-j1", "-DElab.async=false", "-M6144", "-DwarningAsError=true"]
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


def check_prefix(folder, doc):
    cached = read(folder / "cache-modules.txt")
    require(cached == (" ".join(doc["external"]) + "\n").encode(), "wrong cache targets")
    read(folder / "imports/imports.log", EMPTY)
    packages = document(FORMAL / "lake-manifest.json")["packages"]
    upstream = sorted("Upstream " + p["name"] + " " + p["rev"] for p in packages)
    prefix = lines(folder / "preflight.log")
    require(len(packages) == 9 and len(prefix) == 12 and prefix[0] == replay.HEADER
            and prefix[2:-1] == upstream and prefix[-1] == "PASS compiler and libraries",
            "incomplete preflight")
    require(re.fullmatch(r"Lean \(version 4\.36\.0, x86_64-(?:[a-z0-9_]+-)*linux(?:-[a-z0-9_]+)*, commit "
                         + t.TOOLCHAIN + r", Release\)", prefix[1]), "wrong Lean version")
    common = prefix[:-1]
    require(lines(folder / "probe.log") == [*common, PROBE, f"PASS examples {len(replay.EXAMPLES)} output lines"],
            "incomplete import probe")
    require(lines(folder / "imports/examples.log") == replay.EXAMPLES, "wrong example transcript")
    return common, [p["name"] for p in sorted(packages, key=lambda p: p["name"])]


def compiler_paths(out, packages, tag):
    compiler = document(out / "compiler.json")
    require(compiler.keys() == {"command", "path", "source_map"}, "wrong compiler record")
    lean, *flags = compiler["command"]
    require(t.AUDIT == ["-s65536"], "wrong Lean stack option")
    root = PurePosixPath(lean).parents[2]
    require(root.is_absolute() and ".." not in root.parts and str(root / "lean-4.36.0-linux/bin/lean") == lean
            and flags == FLAGS and compiler["source_map"] == t.SOURCE_MAP, "wrong compiler, flags or overlay")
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
    rows = ledger(out / "build.jsonl", receipt["compiled"], 14)
    read(out / "statement.log", EMPTY)
    result = {}
    for name, row in zip(doc["order"], rows, strict=True):
        file = name + ".olean"
        deps = {n: result[n + ".olean"] for n in doc["imports"][name] if n in doc["proof"]}
        cmd = [lean, *FLAGS, *t.AUDIT, "--root=" + str(formal), "-o", str(objects / file),
               str(formal / (name + ".lean"))]
        require(row.keys() == {"module", "source", "deps", "cmd", "log", "objects", "elapsed"}
                and row["module"] == name and row["source"] == doc["proof"][name] and row["deps"] == deps
                and row["cmd"] == cmd and row["log"] == EMPTY,
                f"wrong build step {name}")
        require(row["objects"].keys() == {file}
                and all(re.fullmatch("[0-9a-f]{64}", d) for d in row["objects"].values()),
                f"wrong module artifacts for {name}")
        elapsed(row["elapsed"])
        result.update(row["objects"])
    read(out / "objects.json", receipt["objects"])
    require(len(result) == 14 and document(out / "objects.json") == result, "wrong object ledger")
    t.build_graph(doc, rows, result)


def tests(out, receipt, code, lean):
    records = ledger(out / "tests.jsonl", receipt["tests"], len(replay.TESTS))
    logs = {}
    for name, item in zip(replay.TESTS, records, strict=True):
        elapsed(item["elapsed"])
        require(item.keys() == {"name", "source", "cmd", "rc", "output", "elapsed"}
                and item["name"] == name and item["source"] == sha256(replay.test_source(name, code)).hexdigest()
                and item["cmd"] == [lean, *FLAGS, *t.AUDIT, name + ".lean"]
                and type(item["rc"]) is int and item["rc"] == int(name in replay.NEGATIVE),
                f"wrong test invocation {name}")
        logs[name] = read(out / "checks" / (name + ".log"), item["output"]).decode("utf-8")
    return logs


def inspect(folder, revision, tag):
    require(tag == TAG and re.fullmatch("[0-9a-f]{40}", revision), "wrong tag or revision")
    doc, _, claims, code, expected = replay.inputs()
    prefix, packages = check_prefix(folder, doc)
    out = folder / "proof"
    receipt = document(out / "receipt.json")
    digest = t.digest(out / "receipt.json")
    require(receipt["driver"] == t.digest(FORMAL / "replay.py") and receipt["inputs"] == replay.MAP_HASH,
            "wrong replay driver or inventory")
    read(out / "compiler.json", receipt["compiler"])
    invocation = compiler_paths(out, packages, tag)
    check_build(out, receipt, doc, invocation)
    require(read(out / "examples.log", receipt["physical"]) == read(folder / "imports/examples.log"),
            "changed physical checks")
    reader = read(out / "referee.log", receipt["referee"]).decode()
    raw = lines(folder / "referee-audit.txt")
    require(raw == reader.splitlines()[2 * len(claims):] and raw[0] == "REFEREE_REVISION " + revision,
            "wrong referee audit")
    logs = tests(out, receipt, code, invocation[0])
    result = replay.inspect(doc, claims, expected, reader, logs, revision)
    require(receipt.keys() == result.keys() | {"compiled", "objects", "tests", "referee", "physical",
                                               "compiler", "driver", "inputs", "elapsed"} and
            all(receipt[k] == v for k, v in result.items()), "wrong receipt contents")
    transcript = lines(folder / "lean-replay.log")
    builds = [f"BUILD {i} 14 {m}" for i, m in enumerate(doc["order"], 1)]
    mark = transcript[len(prefix) + len(builds)]
    timing = re.fullmatch(r"COMPILED 14 modules, 14 artifacts, (\d+(?:\.\d+)?) seconds", mark)
    require(timing and 0 < float(timing[1]) <= float(elapsed(receipt["elapsed"])) + 0.01,
            "wrong build summary")
    jobs = [f"TEST {i} {name}" for i, name in enumerate(replay.TESTS, 1)]
    require(transcript == [*prefix, *builds, mark, f"PASS examples {len(replay.EXAMPLES)} output lines",
                           *reader.splitlines(), *jobs, replay.FINAL + " " + digest], "wrong replay transcript")
    metrics = lines(folder / "lean-resources.txt")
    keys = ["wall_seconds", "user_cpu_seconds", "system_cpu_seconds", "peak_rss_kib"]
    require(len(metrics) == 4 and all(re.fullmatch(key + r"=\d+(?:\.\d+)?", value)
                                     for key, value in zip(keys, metrics)), "missing resource report")
    wall = float(metrics[0].split("=")[1])
    require(0 < wall <= 90 * 60 and float(elapsed(receipt["elapsed"])) <= wall + 0.02
            and re.fullmatch(r"peak_rss_kib=[1-9]\d*", metrics[3]), "invalid resource measurements")
    return dict(modules=14, artifacts=14, kernel_declarations=sum(result["declarations"].values()),
                distinct_names=result["totals"][0], exact_contracts=len(claims), named_alterations=len(claims),
                direct_rejections=len(replay.NEGATIVE), model_reports=len(replay.REPORTS["Model"]),
                programs=len(replay.TESTS),
                compiler_sha256=receipt["compiler"], preflight_sha256=t.digest(folder / "preflight.log"),
                probe_sha256=t.digest(folder / "probe.log"), replay_receipt_sha256=digest,
                referee_sha256=t.digest(folder / "referee-audit.txt"),
                replay_log_sha256=t.digest(folder / "lean-replay.log"),
                resources_sha256=t.digest(folder / "lean-resources.txt"))


if __name__ == "__main__":
    if len(sys.argv) != 3 or sys.argv[1] != "--early":
        raise SystemExit("usage: hosted_replay.py --early RUNNER_TEMP")
    check_prefix(Path(sys.argv[2]), replay.inputs()[0])
    print("PASS cache, preflight, 3 imports and finite examples")
