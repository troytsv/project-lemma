"""Verify the archived Linux logs against the pinned proof and local checks.

Run this reader from the trusted checkout. No code is loaded from the logs.
"""
from hashlib import sha256
import json
from pathlib import Path
import re
import sys

FORMAL = Path(__file__).resolve().parents[1] / "formal"
sys.path.insert(0, str(FORMAL))
import replay as driver
from replay import require

EXAMPLES = "c710cd9029989be67c89eca7859e96c1c1ccc8502a4baa01ba92ae9d8fce1fb7"
REFEREE = "cd8a4be48bc26689ef78b9e88d855941cdd184c49be59ab55fb209bb3994ec3e"
KERNEL = "0736932991bb7d5c2cb95efd6eac928b84a6e68ebbba2cbe6107657e2f2b425a"
FLAGS = ["-j1", "-M2500", "-DElab.async=false", "-DwarningAsError=true"]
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


def objects(mapping, names):
    require(mapping.keys() == set(names) and len(set(mapping.values())) == len(names)
            and all(re.fullmatch("[0-9a-f]{64}", value) for value in mapping.values()),
            "wrong object inventory")


def controls(out, changes):
    source = driver.formal_gate.lean_source(driver.ROOTS, changes)
    tests = [s for s in source.splitlines() if not s.startswith(("example ", "#print "))]
    sites = [i for i, s in enumerate(tests, 1) if s.startswith("run_cmd ")]
    expected = [
        f"ChangedTypes.lean:{i}:0: error: {c['theorem']} does not have the independently specified proposition"
        for i, c in zip(sites, changes, strict=True)
    ]
    require(lines(out / "build/alterations.log") == expected, "unexpected altered-type diagnostics")


def proof_checks(folder, revision, counts, claims):
    build = folder / "proof/build"
    for name in counts:
        driver.reports(name, read(build / (name + ".log")).decode())
    read(build / "statement.log", EMPTY)
    read(build / "kernel.log", KERNEL)
    kernel = lines(build / "kernel.log")
    totals = {}
    for row in kernel[:-1]:
        match = re.fullmatch(r"used (\w+) (\d+) of (\d+)", row)
        require(match and match[1] not in totals and 0 < int(match[2]) <= int(match[3]), "kernel report")
        totals[match[1]] = int(match[3])
    require(totals == counts, "kernel inventory differs from receipt")
    report = re.fullmatch(rf"replayed {len(claims)} roots, {len(counts)} modules, "
                          r"(\d+) constants, (\d+) theorems", kernel[-1])
    require(report and int(report[1]) >= int(report[2]) >= len(claims), "missing kernel counts")

    # Only the commit line changes between the local and hosted referee runs.
    raw = lines(folder / "referee-audit.txt")
    require(raw[0] == "REFEREE_REVISION " + revision, "wrong referee revision")
    require(sha256(("\n".join(raw[1:]) + "\n").encode()).hexdigest() == REFEREE,
            "the referee audit differs from the independently checked module and axiom reports")
    require(raw[-1] == f"PASS statement contracts | {len(claims)} exact theorem types"
            and f"PASS module axiom audit | {len(counts)} modules | {sum(counts.values())} kernel declarations" in raw,
            "incomplete referee audit")
    gate = lines(build / "referee.log")
    require(gate == raw[-2*len(claims)-1:-1] + raw, "unexpected statement or referee log")
    return [kernel[-1], *gate]


def measurements(folder):
    metrics = lines(folder / "lean-resources.txt")
    keys = ["wall_seconds", "user_cpu_seconds", "system_cpu_seconds", "peak_rss_kib"]
    require(len(metrics) == 4 and all(re.fullmatch(key + r"=\d+(?:\.\d+)?", val)
                                     for key, val in zip(keys, metrics)), "missing resource report")
    require(0 < float(metrics[0].split("=")[1]) <= 90 * 60
            and re.fullmatch(r"peak_rss_kib=[1-9]\d*", metrics[3]), "invalid resource measurements")


def check_clients(out):
    checked = []
    for name in driver.TESTS:
        if name == "Kernel":
            continue
        text = read(out / "clients" / (name + ".log")).decode()
        if name == "RejectPacking":
            driver.reject_assignments(text)
        else:
            driver.reports(name, text)
        checked.append(f"Checked {name}")
    return checked


def inspect(folder, revision, tag):
    require(tag == "small-leaves-v1.0.0", "wrong release")
    pins, claims, changes, _ = driver.check_inputs()
    out = folder / "proof"
    doc = document(out / "receipt.json")
    version, = lines(out / "version.log")
    require(re.fullmatch(r"Lean \(version 4\.36\.0, x86_64-(?:[a-z0-9_]+-)*linux(?:-[a-z0-9_]+)*, commit "
                         + driver.COMMIT + r", Release\)", version), "wrong Lean version")
    read(folder / "examples.log", EXAMPLES)
    read(out / "examples.log", EXAMPLES)
    read(folder / "lean-errors.log", EMPTY)
    measurements(folder)

    order = pins["order"]
    direct = len(driver.DIRECT)
    scripts = {name: driver.digest(driver.TOOLS / name) for name in driver.SCRIPTS}
    counts = doc["declarations"]
    require(counts.keys() == pins["proof"].keys() and all(type(n) is int and n > 0 for n in counts.values()),
            "bad declaration totals")
    objects(doc["objects"], order)
    logs = {"version.log", "examples.log", "build/kernel.log", "build/referee.log", "build/statement.log",
            "build/alterations.log", *("build/" + m + ".log" for m in order),
            *("clients/" + m + ".log" for m in pins["test_imports"] if m != "Kernel")}
    require({p.relative_to(out).as_posix() for p in out.rglob("*.log")} == logs, "wrong log inventory")
    expected = dict(version=version, flags=FLAGS, scripts=scripts, driver=driver.digest(FORMAL / "replay.py"),
                    sources=driver.digest(FORMAL / "sources.json"), proof=pins["proof"], objects=doc["objects"],
                    contracts=driver.REQUIRED, direct=direct, declarations=counts,
                    checks=pins["checks"], alterations=len(changes),
                    logs={name: driver.digest(out / name) for name in sorted(logs)})
    require(doc == expected, "receipt does not match these inputs")
    gate = proof_checks(folder, revision, counts, claims)
    controls(out, changes)
    reports = check_clients(out)
    wanted = [
        f"Checked {len(order)} sources and {len(claims)} contract entries.",
        " ".join([version, *FLAGS]),
        *lines(out / "examples.log"),
        *(f"Built {i}/{len(order)} {name}" for i, name in enumerate(order, 1)),
        *gate,
        f"Rejected {len(changes)} altered propositions at the intended comparisons.",
        *reports,
        f"PASS 047 | {len(order)} modules | {len(claims)} contracts | "
        f"{len(changes)} alterations | {direct} direct rejections",
    ]
    require(lines(folder / "lean-replay.log") == wanted, "incomplete replay transcript")
    return dict(modules=len(counts), kernel_declarations=sum(counts.values()),
                exact_contracts=len(claims), named_alterations=len(changes), direct_rejections=direct,
                replay_receipt_sha256=driver.digest(out / "receipt.json"),
                referee_sha256=driver.digest(folder / "referee-audit.txt"),
                replay_log_sha256=driver.digest(folder / "lean-replay.log"),
                resources_sha256=driver.digest(folder / "lean-resources.txt"),
                examples_sha256=EXAMPLES,
                log_sha256={name: driver.digest(out / name) for name in sorted(logs)})
