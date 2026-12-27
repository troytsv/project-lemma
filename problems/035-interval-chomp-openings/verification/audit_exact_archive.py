"""Check the 035 release archive against Git and its optional Lean audit receipt."""

import argparse
from graphlib import TopologicalSorter
import hashlib
import io
import json
import lzma
from pathlib import Path
import re
import subprocess
import sys
import tempfile
import zipfile


PROBLEM = "problems/035-interval-chomp-openings"
SCRIPTS = Path("tools/skills/project-lemma-publication/scripts")
FORMAL = f"{PROBLEM}/formal/"
STATEMENT = f"{PROBLEM}/Statement.lean"
CONTRACTS = FORMAL + "theorem-contracts.json"
INVENTORY = FORMAL + "sources.json"
BUNDLES = FORMAL + "bundles/"
ROOTS = ["ReadEvery", "ReadCaps", "ReadMenu", "ReadStrand", "ReadRayLengths",
         "ReadBlind", "PosetReplies"]
REQUIRED_THEOREMS = {
    "Physical.equiv", "CheckEvery.raw", "Interval.Atlas.sharp", "CheckLarge.winner",
    "CheckSix.raw", "CheckEven.raw", "CheckGrowing.raw", "CheckStrand.raw", "CheckCaps.raw",
    "Interval.Atlas.resolution", "CheckSix.exactStart", "CheckOddOffsets.raw",
    "CheckMenu.raw", "CheckBlind.raw", "CheckRayLengths.raw", "PosetReplies.fixed_pairs",
    "PosetReplies.minimal_layers", "PosetReplies.two_rounds", "IntervalReplies.pairs",
    "IntervalReplies.two_moves", "EvenG.LastFront.Reef.loses",
}
LOOSE_LIMIT = 65536
BUNDLE_LIMIT = 64 * 2**20
AXIOMS = {"Classical.choice", "Quot.sound", "propext"}


def require(condition, message):
    if not condition:
        raise ValueError(message)


def digest(data):
    return hashlib.sha256(data).hexdigest()


def distinct(pairs):
    fields = dict(pairs)
    require(len(fields) == len(pairs), "duplicate JSON key")
    return fields


def check_bundle(stream, key, names, sources):
    """Hash exactly one XZ stream, split at the declared module boundaries."""
    decoder = lzma.LZMADecompressor(format=lzma.FORMAT_XZ, memlimit=32 * 2**20)

    def read(limit):
        require(not decoder.eof, f"{key}: short expansion")
        block = b""
        if decoder.needs_input:
            block = stream.read(65536)
            require(block, f"{key}: truncated XZ stream")
        return decoder.decompress(block, max_length=min(limit, 2**20))

    for name in names:
        h = hashlib.sha256()
        remaining = sources[name]["bytes"]
        while remaining:
            chunk = read(remaining)
            remaining -= len(chunk)
            h.update(chunk)
        require(h.hexdigest() == sources[name]["sha256"], f"{key}: wrong digest for {name}")
    while not decoder.eof:
        require(not read(1), f"{key}: extra expanded bytes")
    require(decoder.check == lzma.CHECK_CRC64 and not decoder.unused_data and not stream.read(1),
            f"{key}: expected one CRC64 XZ stream without trailing bytes")


def module_sources(zipped, prefix, members):
    """Derive the referee's logical paths independently of the Lean build scripts."""
    doc = json.loads(zipped.read(prefix + INVENTORY), object_pairs_hook=distinct)
    require(set(doc) == {"schema", "roots", "sources", "bundles"} and
            type(doc["schema"]) is int and doc["schema"] == 1 and doc["roots"] == ROOTS,
            "unexpected source inventory")
    sources, bundles = doc["sources"], doc["bundles"]
    require(isinstance(sources, dict) and len(sources) == 6397 and
            set(ROOTS) <= sources.keys() and "ReadRay" not in sources and
            len({name.lower() for name in sources}) == len(sources), "wrong module inventory")
    expected, groups, loose, imports = {}, {}, set(), {}
    size = 0
    for name, row in sorted(sources.items()):
        require(re.fullmatch(r"[A-Za-z][A-Za-z0-9]*", name), f"invalid module name: {name}")
        path = FORMAL + name + ".lean"
        length, sha = row["bytes"], row["sha256"]
        require(set(row) == {"bytes", "sha256", "imports", "reports"} and
                type(length) is int and 0 < length <= BUNDLE_LIMIT and
                re.fullmatch(r"[0-9a-f]{64}", sha) and type(row["reports"]) is int and
                row["reports"] >= 0 and isinstance(row["imports"], list), f"invalid source pin: {name}")
        external = {"CBulk": {"Lean.Elab.Term"}, "PosetReplies": {"Init"}}.get(name, set())
        imports[name] = set(row["imports"]) - external
        require(len(row["imports"]) == len(imports[name]) + len(external) and
                external <= set(row["imports"]) and imports[name] <= sources.keys(),
                f"invalid dependency list: {name}")
        expected[name] = (name, path, sha)
        if length <= LOOSE_LIMIT:
            loose.add(path)
            require(members.get(path) == sha and zipped.getinfo(prefix + path).file_size == length,
                    f"missing or mismatched loose module: {name}")
        else:
            if not groups or size + length > BUNDLE_LIMIT:
                key = f"part-{len(groups):02d}.xz"
                groups[key] = []
                size = 0
            groups[key].append(name)
            size += length
    reachable = set(ROOTS)
    for name in reversed(list(TopologicalSorter(imports).static_order())):
        if name in reachable:
            reachable.update(imports[name])
    require(reachable == sources.keys() and sum(r["reports"] for r in sources.values()) == 5067,
            "wrong import closure or axiom report count")
    actual = {p for p in members if p.lower().startswith(FORMAL) and p.lower().endswith(".lean")}
    require(actual == loose, "unexpected loose Lean source or packed module shadow")
    require(isinstance(bundles, dict) and len(groups) == 13 and bundles.keys() == groups.keys(),
            "unexpected bundle inventory")
    require({p for p in members if p.lower().startswith(BUNDLES)} == {BUNDLES + k for k in groups},
            "missing or extra ZIP bundle")
    for key, names in groups.items():
        pin = bundles[key]
        path = BUNDLES + key
        expanded = sum(sources[n]["bytes"] for n in names)
        require(set(pin) == {"bytes", "sha256", "expanded", "modules"} and
                pin["modules"] == names and type(pin["expanded"]) is int and
                pin["expanded"] == expanded and type(pin["bytes"]) is int and
                0 < pin["bytes"] == zipped.getinfo(prefix + path).file_size <= BUNDLE_LIMIT and
                members[path] == pin["sha256"], f"{key}: invalid bundle or module order")
        with zipped.open(prefix + path) as stream:
            check_bundle(stream, key, names, sources)
    return expected


def audit_receipt(lines, revision, archive_digest, members, claims, expected):
    def exact(prefix, expected):
        require([line for line in lines if line.startswith(prefix)] == [expected],
                f"missing, duplicate or mismatched receipt line: {expected}")

    def rows(prefix, pattern):
        for line in lines:
            if line.startswith(prefix):
                match = re.fullmatch(pattern, line)
                require(match is not None, f"invalid receipt line: {line}")
                yield match.groups()

    exact("REFEREE_REVISION ", f"REFEREE_REVISION {revision}")
    exact("REPLAY_SOURCE_ZIP_SHA256 ", f"REPLAY_SOURCE_ZIP_SHA256 {archive_digest}")
    exact("ALLOWED_AXIOMS ", "ALLOWED_AXIOMS " + " ".join(sorted(AXIOMS)))
    exact("STATEMENT ", f"STATEMENT {STATEMENT} | sha256={members[STATEMENT]}")
    exact("PASS statement contracts | ", f"PASS statement contracts | {len(claims)} exact theorem types")
    # The full replay ends after the contract edits, extra odd boundary and 125 entry edits.
    exact("PASS Interval Chomp | ",
          f"PASS Interval Chomp | {len(expected)} modules | {len(claims)} contracts | 208 rejections")

    modules = rows("MODULE ", r"MODULE (\S+) \| (\S+) \| sha256=([0-9a-f]{64})")
    require(sorted(modules) == sorted(expected.values()), "receipt module sources differ from ZIP")
    kernel = list(rows("REFEREE_MODULE ", r"REFEREE_MODULE (\S+) (\d+)"))
    require(sorted(name for name, _ in kernel) == sorted(expected), "incomplete kernel declaration coverage")
    # Pin the declaration counts independently of receipt order and the aggregate total.
    encoded = json.dumps(sorted(kernel), separators=(",", ":")).encode("ascii")
    require(digest(encoded) == "9d1b3fa2c4fb9859d4f905110b1abd18461ba893e3a569a0df3f666e34f91d81",
            "unexpected per-module declaration counts")
    total = sum(int(count) for _, count in kernel)
    exact("PASS module axiom audit | ",
          f"PASS module axiom audit | {len(expected)} modules | {total} kernel declarations")

    pairs = []
    for index, claim in enumerate(claims):
        pairs.append((claim["id"], claim["theorem"]))
        pairs.append((claim["id"], f"LemmaPublicationGateExpected{index}"))
    reports = []
    for line in lines:
        if " | axioms:" in line:
            report = re.fullmatch(r"(\S+) \| (\S+) \| axioms: (.+)", line)
            require(report is not None, f"invalid axiom report: {line}")
            claim, theorem, used = report.groups()
            require(used == "none" or set(used.split(", ")) <= AXIOMS, f"unexpected axioms: {line}")
            reports.append((claim, theorem))
    require(sorted(reports) == sorted(pairs), "missing, duplicate or unexpected theorem or statement report")
    return len(expected), len(claims), total


def verify(args):
    sys.path.insert(0, str(args.repo.resolve() / SCRIPTS))
    from audit_release import verify_archive

    require(re.fullmatch(r"[0-9a-f]{40}", args.revision), "expected a full commit SHA")
    require(re.fullmatch(r"interval-chomp-openings-v\d+\.\d+\.\d+", args.tag), "unexpected 035 tag")
    paper = args.assets / (args.tag + ".pdf")
    archive = args.assets / (args.tag + "-sources.zip")
    paper_bytes = paper.read_bytes()
    archive_bytes = archive.read_bytes()
    sha = digest(archive_bytes)
    manifest = (args.assets / "SHA256SUMS.txt").read_text(encoding="ascii").splitlines()
    require(sorted(manifest) == sorted((f"{sha}  {archive.name}", f"{digest(paper_bytes)}  {paper.name}")),
            "SHA256SUMS does not match these assets")

    with tempfile.TemporaryDirectory(prefix="git-tree-", dir=args.scratch) as temp:
        tree = Path(temp).resolve() / "snapshot.tar"
        subprocess.run(["git", "-C", args.repo, "archive", "--format=tar", "--output", tree,
                        args.revision], check=True)
        verify_archive(io.BytesIO(archive_bytes), tree, args.revision, PROBLEM, args.tag, paper_bytes)
    with zipfile.ZipFile(io.BytesIO(archive_bytes)) as zipped:
        prefix = args.tag + "/"
        members = {name.removeprefix(prefix): digest(zipped.read(name)) for name in zipped.namelist()}
        for path in members:
            require("\\" not in path and ":" not in path and not {"", ".", ".."}.intersection(path.split("/")),
                    f"ambiguous ZIP path: {path}")
            if path.lower().startswith(FORMAL):
                require("/.lake/" not in path.lower() and not re.search(r"\.(?:olean|ilean|ir)(?:\.|$)", path, re.I),
                        f"prebuilt Lean output in source ZIP: {path}")
        required = {STATEMENT, CONTRACTS, INVENTORY, PROBLEM + "/verification/examples.py",
                    PROBLEM + "/verification/engine.c", PROBLEM + "/verification/ci_controls.py"}
        required.update(FORMAL + name for name in (
            "lean-toolchain", "replay.py", "proof_inputs.py", "proof_build.py", "proof_audit.py", "ci_groups.py",
            "alterations.json", "audit/entry-controls.json", "audit/Closure.lean.in", "audit/ReplyTests.lean.in",
        ))
        require(required <= members.keys(), f"incomplete source ZIP: {sorted(required - members.keys())}")
        citation = zipped.read(prefix + PROBLEM + "/CITATION.cff").decode("utf-8")
        for key, value in (("version", args.tag.rsplit("-v", 1)[1]),
                           ("url", "https://github.com/troytsv/project-lemma/releases/tag/" + args.tag)):
            fields = re.findall(rf"^{key}:[ \t]*(.+)$", citation, re.M)
            require([s.strip().strip("\"'") for s in fields] == [value], f"CITATION.cff {key} mismatch")
        contracts = json.loads(zipped.read(prefix + CONTRACTS), object_pairs_hook=distinct)
        claims = contracts["claims"]
        names = {claim["theorem"] for claim in claims}
        require(contracts["imports"] == ROOTS and
                82 == len(claims) == len(names) == len({claim["id"] for claim in claims}),
                "wrong contract imports, count or duplicate theorem or ID")
        require(REQUIRED_THEOREMS <= names, f"missing contracts: {sorted(REQUIRED_THEOREMS - names)}")
        expected = module_sources(zipped, prefix, members)
        result = {
            "revision": args.revision,
            "source_zip_sha256": sha,
            "normalized_member_sha256": digest(json.dumps(members, sort_keys=True).encode("ascii")),
            "entries": len(members),
            "pdf_sha256": digest(paper_bytes),
        }
        if args.receipt:
            lines = args.receipt.read_text(encoding="utf-8").splitlines()
            modules, count, declarations = audit_receipt(lines, args.revision, sha, members, claims, expected)
            result.update(modules=modules, exact_contracts=count, kernel_declarations=declarations)
        if args.extract:
            args.extract.mkdir(parents=True)
            zipped.extractall(args.extract)
    print(json.dumps(result, sort_keys=True))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--repo", type=Path, required=True)
    parser.add_argument("--revision", required=True)
    parser.add_argument("--tag", required=True)
    parser.add_argument("--assets", type=Path, required=True)
    parser.add_argument("--scratch", type=Path, help="parent directory for a temporary Git tar archive")
    parser.add_argument("--extract", type=Path, help="fresh parent directory for the exact ZIP")
    parser.add_argument("--receipt", type=Path, help="referee receipt from the selected run and attempt")
    try:
        verify(parser.parse_args())
    except (OSError, KeyError, TypeError, ValueError, lzma.LZMAError,
            subprocess.CalledProcessError, zipfile.BadZipFile) as exc:
        parser.exit(1, f"Archive verification failed: {exc}\n")
