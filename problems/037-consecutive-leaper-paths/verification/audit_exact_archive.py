"""Check the consecutive leaper release archive and optionally its Lean audit receipt."""

import argparse
import hashlib
import io
import json
from pathlib import Path
import re
import subprocess
import sys
import tempfile
import zipfile


PROBLEM = "problems/037-consecutive-leaper-paths"
TAG_PREFIX = "consecutive-leaper-paths"
SCRIPTS = Path("tools/skills/project-lemma-publication/scripts")
STATEMENT = f"{PROBLEM}/Statement.lean"
FORMAL = f"{PROBLEM}/formal/"
SHEET = "3ebfaa8a92b111b82938c311c8ffd1b1276d504b206949f7157165227e869dd1"
# Sorted rows [name, source group, source SHA-256, declarations, direct imports].
# Counts come from the combined kernel audit, independently of the archive map.
CORE = "b380830398788a7fcf0a4f2ee71588aa88f1017660d4ffab74d349343019bc26"
ORIGINS = "7ce1b40a1e59b7a68cd001cb44bdf36203988b9c17e40c2f08dcf4c13a4e17dd"
SHARED = "6a0c03a2cdec201c21204344d7a48fdb614c8d380a37ec4e9981e4e755953a14"
BOARDS = "a745a7cd7933203b49aa1fb7d51a6c33296383f142c7ee8246f5e7fab5ea2050"
WRONG = "01375a5c488ea39e27ae5a61d92feb6451403a02b950bf9422ab991f0b1e6d96"
CONTRACTS = {
    "specification.json": "9843e59fb71524256eabdf18c53faa12b7f555654b499cf84d9a6db1509d555b",
    "theorem-contracts.json": "81e9986bbbc58d3250eafa99dc849e111387a74a4b9f1df3737d2805fd7743c1",
    "alterations.json": "afd2c14156bf854862fc12bb46250ee49cecee58c8a0e1b87e1e14bf41608d34",
    "paths.json": "c27aac502d24dd8dbbd21636b7b0b42dc8fbabbadb9a1063c23baa7ba36cf42d",
}
AXIOMS = {"Classical.choice", "Quot.sound", "propext"}
# SHA-256 of the 160 linked axiom reports joined by LF, without a final LF.
REPORTS = "2169fda381ce1d81ea21c0cca13faedc9e4e58f6e636bc66c2d501f1b02a9dc9"


def require(condition, message):
    if not condition:
        raise ValueError(message)


def digest(data):
    return hashlib.sha256(data).hexdigest()


def fingerprint(value):
    return digest(json.dumps(value, sort_keys=True, separators=(",", ":")).encode("ascii"))


def archive_members(zipped, prefix):
    """Reject duplicate or ambiguous paths before using any member by name."""
    members, seen = {}, set()
    for info in zipped.infolist():
        name = info.filename
        path = name.removeprefix(prefix)
        require(info.orig_filename == name and path != name and "\\" not in path and ":" not in path
                and all(p and p not in (".", "..") and p[-1] not in " ." for p in path.split("/")),
                f"ambiguous ZIP path: {name}")
        kind = (info.external_attr >> 16) & 0o170000
        require(path.casefold() not in seen and kind in (0, 0o100000),
                f"duplicate or nonregular ZIP entry: {path}")
        seen.add(path.casefold())
        if path.lower().startswith(FORMAL):
            require("/.lake/" not in path.lower() and not re.search(r"\.(olean|ilean|ir)(\.|$)", path, re.I),
                    f"prebuilt Lean output in source ZIP: {path}")
        members[path] = digest(zipped.read(info))
    for path in seen:
        require(all(p.as_posix() not in seen for p in Path(path).parents), f"file used as directory: {path}")
    return members


def inventory(members, read):
    """Check the complete proof against fixed inputs without running archived code."""
    def unique(pairs):
        result = dict(pairs)
        require(len(pairs) == len(result), "duplicate proof-map key")
        return result

    raw = read(FORMAL + "proof-map.json")
    driver = read(FORMAL + "replay.py")
    require(re.findall(rb'^MAP_HASH = "(.*)"$', driver, re.M) == [digest(raw).encode("ascii")],
            "driver and map disagree")
    doc = json.loads(raw, object_pairs_hook=unique)
    counts, proof = doc["declarations"], doc["proof"]
    prod, tests = doc["production"], doc["comparisons"]
    require(len(prod) == 215 and len(tests) == 13 and len(counts) == 228 and sum(counts.values()) == 8706
            and set(prod) | set(tests) == proof.keys() == counts.keys() == doc["imports"].keys(),
            "unexpected module inventory")
    rows = [[m, "formal" if m in prod else "tests", proof[m], counts[m], doc["imports"][m]]
            for m in sorted(proof)]
    require(fingerprint(rows) == CORE and fingerprint(doc["origins"]) == ORIGINS
            and fingerprint(doc["shared"]) == SHARED, "changed sources, audits, imports or provenance")

    files = {**doc["files"], "proof-map.json": digest(raw), "replay.py": digest(driver)}
    require(not any(p.lower().endswith(".lean") or p in ("proof-map.json", "replay.py")
                    for p in doc["files"]), "reserved file listed as helper")
    require(files.items() >= CONTRACTS.items() and doc["negative"] == WRONG, "wrong contract inventory")
    files.update({m + ".lean": sha for m, sha in proof.items()})
    pins = {FORMAL + p: sha for p, sha in files.items()}
    require({p for p in members if p.lower().startswith(FORMAL)} == pins.keys(), "unexpected formal file set")
    require(all(p == STATEMENT or p in pins for p in members
                if p.lower().startswith(PROBLEM + "/") and p.lower().endswith(".lean")),
            "unexpected source outside the proof directory")
    pins.update({(SCRIPTS / p).as_posix(): sha for p, sha in doc["shared"].items()})
    pins.update({"LICENSE": doc["license"], STATEMENT: SHEET})
    for path, sha in pins.items():
        require(members.get(path) == sha, f"missing or changed proof input: {path}")

    sheet = json.loads(read(FORMAL + "theorem-contracts.json"))
    claims = sheet["claims"]
    edits = json.loads(read(FORMAL + "alterations.json"))
    routes = json.loads(read(FORMAL + "paths.json"))
    names = [c["theorem"] for c in claims]
    require(len(claims) == 80 and sheet["imports"] == doc["roots"]
            and names == doc["theorems"] == list(routes["counts"])
            and edits.keys() == {c["id"] for c in claims} and len(edits) == 80
            and routes["union"] == 7840 and len(routes["direct"]) == 44, "unexpected contracts or routes")
    boards = [[k, case["sha256"]] for k, case in doc["tests"].items()]
    require(len(boards) == 15 and fingerprint(boards) == BOARDS, "board checks differ")
    return claims, counts, boards


def audit_receipt(lines, revision, archive_digest, members, claims, counts, boards):
    """Compare the ordered referee record and the extra PASS lines from the same replay."""
    require(len(lines) == 646, "expected 621 referee lines, 24 replay checks and one ZIP digest")
    statement = members[STATEMENT]
    expected = [f"REFEREE_REVISION {revision}", "ALLOWED_AXIOMS " + " ".join(sorted(AXIOMS))]
    for name in sorted(counts):
        path = FORMAL + name + ".lean"
        expected.append(f"MODULE {name} | {path} | sha256={members[path]}")
    expected.extend(f"REFEREE_MODULE {name} {counts[name]}" for name in sorted(counts))
    expected.extend(["PASS module axiom audit | 228 modules | 8706 kernel declarations",
                     f"STATEMENT {STATEMENT} | sha256={statement}"])
    reports = lines[len(expected):len(expected) + 160]
    for i, claim in enumerate(claims):
        for j, name in enumerate((claim["theorem"], f"LemmaPublicationGateExpected{i}")):
            row = reports[2*i + j]
            prefix = f"{claim['id']} | {name} | axioms: "
            used = row.removeprefix(prefix)
            require(row.startswith(prefix) and (used == "none" or set(used.split(", ")) <= AXIOMS),
                    f"invalid axiom report for {name}")
    require(digest("\n".join(reports).encode()) == REPORTS, "changed axiom reports")
    require(re.fullmatch(r"PASS fresh leaper proof and checks in [0-9]+\.[0-9]s", lines[-2]),
            "missing completion of fresh replay")
    expected.extend([
        *reports,
        "PASS statement contracts | 80 exact theorem types",
        f"PASS proof inputs {members[FORMAL + 'proof-map.json']} statement {statement}",
        "PASS 228 module sources, 80 contracts, alteration and statement regression checks",
        "PASS toolchain and nine upstream pins",
        *(f"PASS board control {name} {sha}" for name, sha in boards),
        "PASS 15 board checks and 14 regenerated Lean sources",
        f"PASS standalone Statement.lean {statement}",
        "PASS 80 theorem closures, 7840 reachable local declarations, 44 explicit routes",
        "PASS reader regressions on axioms, sheet, counts and kernel routes",
        "PASS 80 exact named proposition rejections",
        lines[-2],
        f"REPLAY_SOURCE_ZIP_SHA256 {archive_digest}",
    ])
    for i, (actual, wanted) in enumerate(zip(lines, expected, strict=True), 1):
        require(actual == wanted, f"receipt line {i}: expected {wanted}")
    return len(counts), len(claims), sum(counts.values())


def verify(args):
    sys.path.insert(0, str(args.repo.resolve() / SCRIPTS))
    from audit_release import verify_archive

    require(re.fullmatch(r"[0-9a-f]{40}", args.revision), "expected a full commit SHA")
    require(re.fullmatch(re.escape(TAG_PREFIX) + r"-v\d+\.\d+\.\d+", args.tag), "unexpected leaper tag")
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
        members = archive_members(zipped, prefix)
        inputs = inventory(members, lambda path: zipped.read(prefix + path))
        result = {
            "revision": args.revision,
            "source_zip_sha256": sha,
            "normalized_member_sha256": digest(json.dumps(members, sort_keys=True).encode("ascii")),
            "entries": len(members),
            "pdf_sha256": digest(paper_bytes),
        }
        if args.receipt:
            lines = args.receipt.read_text(encoding="utf-8").splitlines()
            modules, count, declarations = audit_receipt(lines, args.revision, sha, members, *inputs)
            result.update(modules=modules, exact_contracts=count, kernel_declarations=declarations,
                          distinct_mutations=80, board_checks=15, route_roots=80, route_union=7840, routes=44)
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
    parser.add_argument("--scratch", type=Path, help="parent directory for a transient Git tar archive")
    parser.add_argument("--extract", type=Path, help="fresh parent directory for the exact ZIP")
    parser.add_argument("--receipt", type=Path, help="authoritative referee receipt from the selected run/attempt")
    try:
        verify(parser.parse_args())
    except (OSError, KeyError, ValueError, subprocess.CalledProcessError, zipfile.BadZipFile) as exc:
        parser.exit(1, f"Archive verification failed: {exc}\n")
