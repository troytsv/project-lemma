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

TAG = "cover-25-9-6-v1.0.0"
PROBE = "PASS 4 upstream imports in one environment, no earlier proof objects"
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
    require(lines(folder / "probe.log") == [*common, PROBE],
            "incomplete import probe")
    require(lines(folder / "walk.log") == [
        "PASS " + doc["proof"]["FinalCover"],
        "Walks and LocalCost agree. Each passed 1206 cells, 1139 steps, controls 138 576 584",
        "Matching 139 copies both rejected for odd (15,11)",
    ], "wrong recurrence check or proof source")
    require(lines(folder / "example.log") == [
        "1964717 blocks cover 177100 six-sets. 451 require special blocks.",
        "Hot pairs for omitted labels 1 to 5 = 67 67 68 68 78",
        "Smaller label only, excess over general and refined totals = 469200 586500",
        "Half to each face, then by pair = 234600 175950 175950",
        "Largest excess over the refined allowance = 39100",
        "Half to each face, then by class = 195500 195500 195500",
    ], "wrong cover, request list or distribution")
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
    rows = ledger(out / "build.jsonl", receipt["compiled"], 4)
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
        read(out / "compilation" / (name + ".log"), EMPTY)
        elapsed(row["elapsed"])
        result.update(row["objects"])
    read(out / "objects.json", receipt["objects"])
    require(len(result) == 4 and document(out / "objects.json") == result, "wrong object ledger")
    return result


def tests(out, receipt, paths, proof):
    lean, objects, _ = paths
    work = objects.parent / "checks"
    client = objects.parent / "client"
    client_obj = "Cover2213Client.olean"
    plain_path = document(out / "compiler.json")["path"]
    records = ledger(out / "tests.jsonl", receipt["tests"], len(replay.TESTS))
    logs, emitted = {}, {}
    for name, item in zip(replay.TESTS, records, strict=True):
        elapsed(item["elapsed"])
        cmd = [lean, *FLAGS, *t.AUDIT, "--root=" + str(work)]
        path = plain_path
        if name == "Cover2213Client":
            cmd.extend(["-o", str(client / client_obj)])
        if name == "Cover2213Check":
            path = ":".join([str(objects), str(client), *plain_path.split(":")[1:]])
        cmd.append(str(work / (name + ".lean")))
        require(item.keys() == {"name", "source", "cmd", "cwd", "path", "inputs", "produced",
                                "rc", "output", "elapsed"}
                and item["name"] == name and item["source"] == sha256(replay.test_source(name)).hexdigest()
                and item["cmd"] == cmd and item["cwd"] == str(objects) and item["path"] == path
                and item["inputs"] == {**proof, **emitted}
                and type(item["rc"]) is int and item["rc"] == 0,
                f"wrong test invocation or object binding {name}")
        produced = item["produced"]
        if name == "Cover2213Client":
            require(produced.keys() == {client_obj} and re.fullmatch("[0-9a-f]{64}", produced[client_obj]),
                    "missing client hash")
            emitted = produced
        else:
            require(produced == {}, "unexpected test artifact")
        logs[name] = read(out / "checks" / (name + ".log"), item["output"]).decode("utf-8")
        require("\r" not in logs[name], "non-Linux log")
    return logs


def inspect(folder, revision, tag):
    require(tag == TAG and re.fullmatch("[0-9a-f]{40}", revision), "wrong tag or revision")
    doc, _, claims = replay.inputs()
    prefix, packages = check_prefix(folder, doc)
    out = folder / "proof"
    receipt = document(out / "receipt.json")
    digest = t.digest(out / "receipt.json")
    require(receipt["driver"] == t.digest(FORMAL / "replay.py") and receipt["inputs"] == replay.MAP_HASH,
            "wrong replay driver or inventory")
    read(out / "compiler.json", receipt["compiler"])
    invocation = compiler_paths(out, packages, tag)
    proof = check_build(out, receipt, doc, invocation)
    read(folder / "lean-errors.log", EMPTY)
    reader = read(out / "referee.log", receipt["referee"]).decode()
    raw = lines(folder / "referee-audit.txt")
    require(raw == reader.splitlines()[2 * len(claims):] and raw[0] == "REFEREE_REVISION " + revision,
            "wrong referee audit")
    logs = tests(out, receipt, invocation, proof)
    result = replay.inspect(doc, claims, reader, logs, revision)
    require(receipt.keys() == result.keys() | {"compiled", "objects", "tests", "referee",
                                               "compiler", "driver", "inputs", "elapsed"} and
            all(receipt[k] == v for k, v in result.items()), "wrong receipt contents")
    transcript = lines(folder / "lean-replay.log")
    builds = [f"BUILD {i} 4 {m}" for i, m in enumerate(doc["order"], 1)]
    mark = transcript[len(prefix) + len(builds)]
    timing = re.fullmatch(r"COMPILED 4 modules, 4 artifacts, (\d+(?:\.\d+)?) seconds", mark)
    require(timing and 0 < float(timing[1]) <= float(elapsed(receipt["elapsed"])) + 0.01,
            "wrong build summary")
    jobs = [f"TEST {i} {name}" for i, name in enumerate(replay.TESTS, 1)]
    require(transcript == [*prefix, *builds, mark,
                           *reader.splitlines(), *jobs, replay.FINAL + " " + digest], "wrong replay transcript")
    metrics = lines(folder / "lean-resources.txt")
    keys = ["wall_seconds", "user_cpu_seconds", "system_cpu_seconds", "peak_rss_kib"]
    require(len(metrics) == 4 and all(re.fullmatch(key + r"=\d+(?:\.\d+)?", value)
                                     for key, value in zip(keys, metrics)), "missing resource report")
    wall = float(metrics[0].split("=")[1])
    require(0 < wall <= 90 * 60 and float(elapsed(receipt["elapsed"])) <= wall + 0.02
            and re.fullmatch(r"peak_rss_kib=[1-9]\d*", metrics[3]), "invalid resource measurements")
    return dict(modules=4, artifacts=4, kernel_declarations=sum(result["declarations"].values()),
                distinct_names=result["kernel_slots"], exact_contracts=len(claims),
                named_alterations=len(replay.evidence.NEGATIVES), axiom_reports=result["reports"],
                applications=len(replay.evidence.APPLICATIONS), programs=len(replay.TESTS),
                common_inventory_sha256=result["common_sha256"],
                walk_sha256=t.digest(folder / "walk.log"), example_sha256=t.digest(folder / "example.log"),
                compiler_sha256=receipt["compiler"], preflight_sha256=t.digest(folder / "preflight.log"),
                probe_sha256=t.digest(folder / "probe.log"), replay_receipt_sha256=digest,
                referee_sha256=t.digest(folder / "referee-audit.txt"),
                replay_log_sha256=t.digest(folder / "lean-replay.log"),
                resources_sha256=t.digest(folder / "lean-resources.txt"))


if __name__ == "__main__":
    if len(sys.argv) != 3 or sys.argv[1] != "--early":
        raise SystemExit("usage: hosted_replay.py --early RUNNER_TEMP")
    check_prefix(Path(sys.argv[2]), replay.inputs()[0])
    print("PASS cache, preflight, 4 imports, walk table and covering example")
