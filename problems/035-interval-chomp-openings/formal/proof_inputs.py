"""Reconstruct the exact Lean sources in an empty directory."""
from graphlib import TopologicalSorter
from hashlib import sha256
import json
import lzma
import os
from pathlib import Path
import re


HERE = Path(__file__).resolve().parent
PROBLEM = HERE.parent
SCRIPTS = Path("tools/skills/project-lemma-publication/scripts")
ROOTS = ["ReadEvery", "ReadCaps", "ReadMenu", "ReadStrand", "ReadRayLengths",
         "ReadBlind", "PosetReplies"]
FIXED_ROOTS = ["ReadBlind", "PosetReplies"]
PIN = "990729c77586704503fbea59160d17dd2b63c38bdf9819118018902bf5deaef6"
VERSION = "leanprover/lean4:v4.36.0"
LIMIT = 64 * 2**20
LOOSE = 65536
TOOLS = {
    "formal_gate.py": "ef6c22937e37fdad6f5700d79bc4f70e3220b3dc5bff451c7830b6ca07a3bbd6",
    "referee.py": "211902548e0db0c79672f24ace57668815812823f31e9e46ba4597cd83b5c1c7",
    "referee_statements.py": "de0ff7d600e8e20c0fcd4cae8ea63b22f3c3f8fa7a2db6019a3dc8d7f30af2da",
}
# Only these pinned sources use the hex literal elaborator or tactic macros.
EXTENSIONS = {
    "CBulk": b"elab",
    "ArchOrder": b"macro",
    "CrestPassLakeBottom": b"macro",
    "CrestPassLakePairs": b"macro",
    "CrestPassFour": b"macro",
    "CrestPassShadeTail": b"macro",
}
REVIEW = (b"sorry admit axiom native_decide native unsafe partial opaque run_cmd run_tac "
          b"extern implemented_by skipKernelTC elab macro meta").split()


def require(ok, reason):
    if not ok:
        raise ValueError(reason)


def digest(data):
    return sha256(data).hexdigest()


def file_hash(path):
    with path.open("rb") as f:
        h = sha256()
        for block in iter(lambda: f.read(1024 * 1024), b""):
            h.update(block)
    return h.hexdigest()


def distinct(pairs):
    data = dict(pairs)
    require(len(data) == len(pairs), "duplicate JSON key")
    return data


def checked_bytes(path, expected, size=None):
    require(path.is_file() and not path.is_symlink(), f"missing or linked file {path.name}")
    if size is not None:
        require(path.stat().st_size == size, f"wrong byte count for {path.name}")
    data = path.read_bytes()
    require(digest(data) == expected, f"wrong SHA-256 for {path.name}")
    return data


def checked_json(path, expected):
    return json.loads(checked_bytes(path, expected), object_pairs_hook=distinct)


def graph(pins):
    return {n: [d for d in row["imports"] if d in pins] for n, row in pins.items()}


def closure(deps, roots):
    pending, seen = list(roots), set()
    while pending:
        name = pending.pop()
        if name not in seen:
            seen.add(name)
            pending.extend(deps[name])
    return seen


def grouping(pins):
    parts = []
    size = 0
    for name in sorted(pins):
        length = pins[name]["bytes"]
        require(type(length) is int and 0 < length <= LIMIT, f"{name}: invalid source size")
        if length <= LOOSE:
            continue
        if not parts or size + length > LIMIT:
            parts.append([])
            size = 0
        parts[-1].append(name)
        size += length
    return {f"part-{i:02d}.xz": names for i, names in enumerate(parts)}


def inventory():
    doc = checked_json(HERE / "sources.json", PIN)
    require(set(doc) == {"schema", "sources", "roots", "bundles"} and doc["schema"] == 1,
            "unknown inventory")
    pins, parts = doc["sources"], doc["bundles"]
    require(doc["roots"] == ROOTS and len(pins) == 6397, "proof inventory differs")
    require(len({k.lower() for k in pins}) == len(pins), "case-insensitive name collision")
    for name, row in pins.items():
        require(re.fullmatch(r"[A-Za-z][A-Za-z0-9]*", name), f"invalid module name {name}")
        require(set(row) == {"bytes", "sha256", "imports", "reports"}, f"{name}: bad pin")
        allowed = {"Lean.Elab.Term"} if name == "CBulk" else {"Init"} if name == "PosetReplies" else set()
        require(set(row["imports"]) - pins.keys() == allowed, f"{name}: external import")
    require(sum(r["reports"] for r in pins.values()) == 5067, "axiom print count")
    deps = graph(pins)
    require(closure(deps, ROOTS) == pins.keys(), "module outside advertised import closures")
    require(len(list(TopologicalSorter(deps).static_order())) == len(pins), "dependency inventory")
    groups = grouping(pins)
    require(len(groups) == 13 and groups.keys() == parts.keys(), "bundle set differs")
    for name, members in groups.items():
        item = parts[name]
        size = sum(pins[n]["bytes"] for n in members)
        require(set(item) == {"bytes", "sha256", "expanded", "modules"} and
                item["modules"] == members and item["expanded"] == size <= LIMIT and
                0 < item["bytes"] <= LIMIT, f"{name}: bad ordered manifest")
    return pins, parts


def payload(data, expected):
    require(0 < expected <= LIMIT, "invalid bundle expansion size")
    decoder = lzma.LZMADecompressor(format=lzma.FORMAT_XZ, memlimit=32 * 2**20)
    expanded = decoder.decompress(data, max_length=expected + 1)
    require(decoder.check == lzma.CHECK_CRC64 and decoder.eof and not decoder.unused_data
            and len(expanded) == expected, "invalid, truncated or multiple XZ streams")
    return expanded


def check_source(name, raw, row):
    require(len(raw) == row["bytes"] and digest(raw) == row["sha256"],
            f"{name}: reconstructed source differs")
    imports = [x.strip().decode("ascii") for x in re.findall(rb"^import[ \t]+([^\r\n]+)", raw, re.M)]
    require(imports == row["imports"], f"{name}: unexpected import list")
    require(raw.count(b"#print axioms") == row["reports"], f"{name}: axiom print count")
    for token in REVIEW:
        if token in raw and re.search(rb"\b" + token + rb"\b", raw):
            require(EXTENSIONS.get(name) == token, f"{name}: review {token!r}")


def output(path, raw):
    with path.open("xb") as stream:
        stream.write(raw)


def expand(formal, pins, parts):
    # Streams contain only the bytes of Lean files, with no embedded paths.
    loose = {n for n in pins if pins[n]["bytes"] <= LOOSE}
    require(set((HERE / "bundles").iterdir()) == {HERE / "bundles" / k for k in parts},
            "bundle directory differs")
    actual = set()
    for root, dirs, files in os.walk(HERE):
        require(not any((Path(root)/n).is_symlink() for n in [*dirs, *files]), "unexpected symlink")
        for name in files:
            require(not re.search(r"\.(?:olean|ilean|ir)(?:\.|$)", name, re.I),
                    f"precompiled input {name}")
            if name.lower().endswith(".lean"):
                actual.add(Path(root) / name)
    require(actual == {HERE / (n + ".lean") for n in loose}, "missing or extra loose Lean file")
    for n in sorted(loose):
        src = HERE / (n + ".lean")
        require(src.stat().st_size == pins[n]["bytes"], f"{n}: wrong byte count")
        raw = src.read_bytes()
        check_source(n, raw, pins[n])
        output(formal / src.name, raw)
    for key in sorted(parts):
        entry = parts[key]
        data = checked_bytes(HERE / "bundles" / key, entry["sha256"], entry["bytes"])
        block = payload(data, entry["expanded"])
        pos = 0
        for n in entry["modules"]:
            after = pos + pins[n]["bytes"]
            raw = block[pos:after]
            check_source(n, raw, pins[n])
            output(formal / (n + ".lean"), raw)
            pos = after
        require(pos == len(block), f"{key}: unconsumed bytes")
        print(f"Verified {key} | {len(entry['modules'])} files | {pos} bytes", flush=True)
    require({p.stem for p in formal.glob("*.lean")} == pins.keys(), "expansion incomplete")
    for n, pin in pins.items():
        require(file_hash(formal / (n + ".lean")) == pin["sha256"], f"{n}: expansion readback")


def prepare(out):
    pins, parts = inventory()
    require((HERE / "lean-toolchain").read_text().strip() == VERSION, "wrong toolchain pin")
    require((HERE / ".gitattributes").read_text() == "*.lean -text\n*.xz binary\n",
            "missing Git line-ending protection")
    root = out / "source"
    formal = root / "problems" / PROBLEM.name / "formal"
    formal.mkdir(parents=True)
    scripts = root / SCRIPTS
    scripts.mkdir(parents=True)
    for filename, expected in TOOLS.items():
        output(scripts / filename, checked_bytes(HERE.parents[2] / SCRIPTS / filename, expected))
    expand(formal, pins, parts)
    output(formal / "lean-toolchain", (HERE / "lean-toolchain").read_bytes())
    output(formal / "theorem-contracts.json", (HERE / "theorem-contracts.json").read_bytes())
    output(formal.parent / "Statement.lean", (PROBLEM / "Statement.lean").read_bytes())
    print(f"Verified {len(pins)} source files | {sum(r['bytes'] for r in pins.values())} bytes")
    return formal, pins
