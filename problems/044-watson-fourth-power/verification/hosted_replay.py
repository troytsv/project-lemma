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

EXAMPLES = "76a72ff52ea0a2b28b1da4ecd3229a5f91129484d42e71c5eade314f49ac1f9c"
REFEREE = "b4afd345f7ee98a221217cf755f85a511414d46241f001f2888c8a11985fa697"
KERNEL = "1bfe8a5e5ffba5447dde0b129095b26e828ae0379b612185f1e1f3a115787490"
FLAGS = ["-j1", "-M3700", "-DElab.async=false", "-DwarningAsError=true"]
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
        read(build / (name + ".log"), EMPTY)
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


def check_clients(out, receipt, counts):
    logs = out / "clients"
    objects(receipt["client_objects"], driver.CLIENTS)
    for name in driver.CLIENTS:
        read(logs / (name + ".log"), EMPTY)
    reports = {name: lines(logs / (name + ".log")) for name in driver.READERS}
    inventory = driver.inspect_readers(reports, counts)
    require(receipt["client_declarations"] == {m: inventory[m] for m in driver.CLIENTS},
            "client inventory mismatch")
    for name in driver.REJECTIONS:
        driver.require_rejections(name, read(logs / (name + ".log")).decode())
    return [f"Checked {sum(inventory.values())} declarations across proof and client modules.",
            f"Rejected {driver.DIRECT} direct changes at the required assignments."]


def inspect(folder, revision, tag):
    require(tag == "watson-fourth-power-v1.0.0", "wrong release")
    pins, claims, changes, _ = driver.check_inputs()
    out = folder / "proof"
    doc = document(out / "receipt.json")
    version, = lines(out / "version.log")
    require(re.fullmatch(r"Lean \(version 4\.36\.0, x86_64-(?:[a-z0-9_]+-)*linux(?:-[a-z0-9_]+)*, commit "
                         + driver.COMMIT + r", Release\)", version), "wrong Lean version")
    read(folder / "examples.log", EXAMPLES)
    read(folder / "lean-errors.log", EMPTY)
    measurements(folder)

    order = pins["order"]
    direct = driver.DIRECT
    scripts = {name: driver.digest(driver.TOOLS / name) for name in driver.SCRIPTS}
    counts = doc["declarations"]
    require(counts.keys() == pins["proof"].keys() and all(type(n) is int and n > 0 for n in counts.values()),
            "bad declaration totals")
    objects(doc["objects"], order)
    logs = {"version.log", "build/kernel.log", "build/referee.log", "build/statement.log",
            "build/alterations.log", "build/operation.log", *("build/" + m + ".log" for m in order),
            *("clients/" + m + ".log" for m in pins["test_imports"] if m not in ("Kernel", "Operation"))}
    require({p.relative_to(out).as_posix() for p in out.rglob("*.log")} == logs, "wrong log inventory")
    expected = dict(version=version, flags=FLAGS, scripts=scripts, driver=driver.digest(FORMAL / "replay.py"),
                    sources=driver.digest(FORMAL / "sources.json"), proof=pins["proof"], objects=doc["objects"],
                    contracts=driver.REQUIRED, direct=direct, declarations=counts,
                    rejected=len(changes), client_objects=doc["client_objects"],
                    client_declarations=doc["client_declarations"])
    require(doc == expected, "receipt does not match these inputs")
    gate = proof_checks(folder, revision, counts, claims)
    _, dimensions = driver.product_tests(claims, changes)
    controls(out, dimensions)
    operation = read(out / "build/operation.log").decode()
    require(len(operation.splitlines()) == 2 and
            list(driver.referee.parse_axiom_reports(operation)) ==
            ["WatsonOperation.noAddition", "WatsonOperation.incompatible"],
            "wrong additive control")
    reports = check_clients(out, doc, counts)
    wanted = [
        f"Checked {len(order)} sources and {len(claims)} contract entries.",
        " ".join([version, *FLAGS]),
        *(f"Built {i}/{len(order)} {name}" for i, name in enumerate(order, 1)),
        *gate,
        "Refuted the original additive alteration for every label count, including 609.",
        f"Rejected {len(changes)} altered propositions at the intended comparisons.",
        *reports,
        f"PASS Watson | {len(order)} modules | {len(claims)} contracts | "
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
