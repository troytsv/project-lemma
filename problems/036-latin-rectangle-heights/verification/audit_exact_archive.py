"""Check the Latin rectangle release archive and optionally its Lean audit receipt."""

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


PROBLEM = "problems/036-latin-rectangle-heights"
TAG_PREFIX = "latin-rectangle-heights"
SCRIPTS = Path("tools/skills/project-lemma-publication/scripts")
STATEMENT = f"{PROBLEM}/Statement.lean"
FORMAL = f"{PROBLEM}/formal/"
MAP = "92a0cf349950d6fc30757a9095bc2a050fbff018c4f5af73a0115a70aa93159e"
DRIVER = "a0aec2aac5bdcaf230d811dd704af1527e98d6c47e8d1a51dfacf4d65d05cac1"
SHEET = "95f0ba5de7b779586155939b4186571143553159da1298c4b2c83a8ce636710b"
AXIOMS = {"Classical.choice", "Quot.sound", "propext"}
# SHA-256 of the 274 linked axiom reports joined by LF, without a final LF.
REPORTS = "cae9ffd91c27ab831aebc58539fc31f652f3006b2238325940007a324836cdbd"


def require(condition, message):
    if not condition:
        raise ValueError(message)


def digest(data):
    return hashlib.sha256(data).hexdigest()


def inventory(members, read):
    """Check the proof inputs independently of replay.py, even before a build."""
    require(members.get(FORMAL + "proof-map.json") == MAP and
            members.get(FORMAL + "replay.py") == DRIVER, "wrong proof map or driver")
    doc = json.loads(read(FORMAL + "proof-map.json"))
    counts = doc["declarations"]
    require(len(counts) == 106 and counts.keys() == doc["proof"].keys() and
            sum(counts.values()) == 1274, "unexpected declaration inventory")
    sources = {FORMAL + name + ".lean": sha for name, sha in doc["proof"].items()}
    actual = {p for p in members if p.lower().startswith(FORMAL) and p.lower().endswith(".lean")}
    require(actual == sources.keys(), "incomplete or extra module sources")
    pins = {"LICENSE": doc["license"], **sources}
    pins.update({FORMAL + p: sha for p, sha in doc["files"].items()})
    pins.update({(SCRIPTS / p).as_posix(): sha for p, sha in doc["shared"].items()})
    for path, sha in pins.items():
        require(members.get(path) == sha, f"missing or changed proof input: {path}")
    require(members.get(STATEMENT) == SHEET, "missing or changed statement sheet")
    claims = json.loads(read(FORMAL + "theorem-contracts.json"))["claims"]
    routes = json.loads(read(FORMAL + "paths.json"))
    groups = (routes, routes["growth"], routes["bridges"])
    sizes = [(len(g["roots"]), g["vertices"], g["edges"]) for g in groups]
    require(len(claims) == 137 and sizes == [(12, 828, 3185), (4, 234, 607), (7, 703, 2502)],
            "unexpected statement or dependency inventory")
    roots = [{name: row["count"] for name, row in g["roots"].items()} for g in groups]
    require([c["theorem"] for c in claims[-7:]] == list(roots[-1]), "median and assignment contract order")

    # Count distinct changes. Controlled unfolding also repeats full and term checks.
    prefixes = ("", "track-", "median-", "assignment-")
    tables = [json.loads(read(FORMAL + p + "checks.json")) for p in prefixes]
    full, term, only, expanded = ({item for table in tables for item in table[k]}
                                  for k in ("full", "apply", "expanded_only", "expanded"))
    files = ["alterations.json", *(p + "edits.json" for p in prefixes[1:])]
    changes = {row["id"] for p in files for row in json.loads(read(FORMAL + p))}
    require((len(full), len(term), len(only), len(expanded), len(full & expanded)) ==
            (256, 39, 9, 172, 124) and len(changes) == 304 and full | term | only == changes
            and term | only == expanded - full, "incorrect mutation partition")
    return claims, counts, roots


def audit_receipt(lines, revision, archive_digest, members, claims, counts, roots):
    """Compare the ordered referee record and the extra PASS lines from the same replay."""
    require(len(lines) == 514, "expected 491 referee lines, 22 replay checks and one ZIP digest")
    statement = members[STATEMENT]
    expected = [f"REFEREE_REVISION {revision}", "ALLOWED_AXIOMS " + " ".join(sorted(AXIOMS))]
    for name in sorted(counts):
        path = FORMAL + name + ".lean"
        expected.append(f"MODULE {name} | {path} | sha256={members[path]}")
    expected.extend(f"REFEREE_MODULE {name} {counts[name]}" for name in sorted(counts))
    expected.extend(["PASS module axiom audit | 106 modules | 1274 kernel declarations",
                     f"STATEMENT {STATEMENT} | sha256={statement}"])
    reports = lines[len(expected):len(expected) + 274]
    for i, claim in enumerate(claims):
        for j, name in enumerate((claim["theorem"], f"LemmaPublicationGateExpected{i}")):
            row = reports[2*i + j]
            prefix = f"{claim['id']} | {name} | axioms: "
            used = row.removeprefix(prefix)
            require(row.startswith(prefix) and (used == "none" or set(used.split(", ")) <= AXIOMS),
                    f"invalid axiom report for {name}")
    require(digest("\n".join(reports).encode()) == REPORTS, "changed axiom reports")
    require(re.fullmatch(r"PASS fresh Latin rectangle proof and checks in [0-9]+\.[0-9]s", lines[-2]),
            "missing completion of fresh replay")
    expected.extend([
        *reports,
        "PASS statement contracts | 137 exact theorem types",
        f"PASS proof inputs {MAP} statement {statement}",
        "PASS 106 module sources, 137 contracts, alteration and statement regression checks",
        "PASS toolchain and nine upstream pins",
        f"PASS standalone Statement.lean {statement}",
        f"PASS local dependencies {roots[0]}",
        f"PASS growth dependencies {roots[1]}",
        f"PASS median and assignment dependencies {roots[2]}",
        "PASS missing direct steps, axiom and coverage regressions",
        "PASS 256 full negative diagnostics | 39 term mismatches with 25 positive neighbors | 9 controlled-only negatives",
        "PASS controlled unfolding 26+19+6+6+1 positive, 70+57+19+20+6 negative | 124 full overlaps",
        "PASS cyclic rounding 10 21 I 18068/3",
        "PASS cyclic rounding 11 21 I 19400/3",
        "PASS literal display 2x10 504 mistaking positions for entries 480",
        "PASS wide_test 3I: 156 inverted: 132",
        "PASS physical histogram [('16/3', 96), ('20/3', 48), ('8', 24), ('8/3', 48)]",
        "PASS two n=3 Latin=12 A=4/3 f=4/81",
        "PASS three N=1 n=4 words=1 repeats=1 ordered_ideal=24 mean_normalized=1/8",
        "PASS column_control 2x2 raw/Latin counts fixed=2/1 labeled=4/2 min raw 0 = min Latin 0",
        "PASS three_four any [(2, 1152), (4, 2592), (6, 5952), (8, 3456), (10, 576), (12, 96)]",
        "PASS median_rows PASS even Latin rows and inverse-orientation control",
        "PASS bin_rows bin geometry 24 sum twice bills 123992 diagonal 4896 max twice movement 7",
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
    require(re.fullmatch(re.escape(TAG_PREFIX) + r"-v\d+\.\d+\.\d+", args.tag), "unexpected Latin rectangle tag")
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
                          distinct_mutations=304, full_rejections=256, term_rejections=39, term_positives=25,
                          controlled_only_rejections=9, controlled_negatives=172, controlled_positives=58,
                          controlled_full_overlap=124, route_roots=23, route_union=882, route_edges=3332)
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
    except (OSError, ValueError, subprocess.CalledProcessError, zipfile.BadZipFile) as exc:
        parser.exit(1, f"Archive verification failed: {exc}\n")
