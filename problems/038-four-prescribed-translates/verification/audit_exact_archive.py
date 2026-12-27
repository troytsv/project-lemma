"""Check the prescribed-translates release archive and optionally its Lean audit receipt."""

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


PROBLEM = "problems/038-four-prescribed-translates"
TAG_PREFIX = "four-prescribed-translates"
SCRIPTS = Path("tools/skills/project-lemma-publication/scripts")
STATEMENT = f"{PROBLEM}/Statement.lean"
FORMAL = f"{PROBLEM}/formal/"
SHEET = "f404f3c6d179a66a5d66dcd347d019cca69c3a528810994f8f917877222fda3c"
PROOF_MAP = "353219960400bd513d60cfa7ab8d730dcfa8718a336fbd80d07bf04c28ba5c73"
REPLAY = "1253b09f996afb91478d36d079df2c3d54ffc03c092d8b3c6472698272b0693e"
ATTRIBUTES = "3131783d82f971e1a661deab7c0888410a6cdf225968b5a0989816e70a1878c6"
EXAMPLES = {
    "four.py": "95249a5393e0479be79927b2ca6ab34d0f700bfae266aa9e1a4e10bef8dd9848",
    "README.md": "e45a7bf29931804b8e41ac6a6bf2c207bd537b8d1f535dcd2642b21beccf7fe7",
}
AXIOMS = {"Classical.choice", "Quot.sound", "propext"}
# SHA-256 of the 134 linked axiom reports joined by LF, without a final LF.
REPORTS = "a8fa6054ce7c59946846c1b3d895f2075bbf19ede1a489d95059e73be91d90e4"
# Names are in replay order. Numbers are rejected alterations within that program.
TESTS = {
    "triple": "Closure EveryLevel IntegerInterface Alterations:23",
    "grid": "Closure EveryLevel Alterations:26",
    "fibres": "Audit Boundary SingleFourFibresEight SingleFourFibresFree Gate Changed:23",
    "equality": "Closure EveryLevel Independent Alterations:41",
    "charges": "Closure EveryLevel Independent Alterations:41",
    "plane": "Closure EveryLevel Alterations:32",
    "deletion": "Audit Boundary Gate Changed:47",
    "joint": "Closure EveryLevel Independent Alterations:47",
    "recognition": "Closure EveryLevel Independent Evaluate Alterations:59",
    "combined": "Alterations:2 Folded Supplement Contrasts",
}
FINISH = "PASS fresh three- and four-shift replay in "


def require(condition, message):
    if not condition:
        raise ValueError(message)


def digest(data):
    return hashlib.sha256(data).hexdigest()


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


def tests():
    for group, words in TESTS.items():
        for record in words.split():
            name, _, count = record.partition(":")
            yield f"{group}/{name}", count


def inventory(members, read):
    """Read the pinned proof, helper and example inventory without executing it."""
    raw = read(FORMAL + "proof-map.json")
    require(digest(raw) == PROOF_MAP, "wrong proof map")
    doc = json.loads(raw)
    counts, proof = doc["declarations"], doc["proof"]
    require(len(proof) == 95 and proof.keys() == counts.keys() and sum(counts.values()) == 1425,
            "unexpected module inventory")
    require(len(doc["shared"]) == 4 and len(doc["boards"]) == 10 and len(doc["checks"]) == 9,
            "unexpected helper inventory")
    for group, section in doc["checks"].items():
        expected = {t.split("/")[1] for t, _ in tests() if t.startswith(group + "/")}
        require(section["programs"].keys() == expected, f"wrong tests for {group}")
    files = {**doc["files"], "proof-map.json": PROOF_MAP, "replay.py": REPLAY}
    files.update({m + ".lean": sha for m, sha in proof.items()})
    pins = {FORMAL + p: sha for p, sha in files.items()}
    examples = PROBLEM + "/checks/"
    pins.update({examples + p: sha for p, sha in EXAMPLES.items()})
    require({p for p in members if p.lower().startswith((FORMAL, examples))} == pins.keys(),
            "unexpected formal or example file set")
    for path in members:
        lower = path.lower()
        if lower.startswith(PROBLEM + "/"):
            require(not ("/.lake/" in lower or "/__pycache__/" in lower or
                         re.search(r"\.(olean|ilean|ir|pyc)(\.|$)", lower)), f"compiled file: {path}")
            if lower.endswith(".lean"):
                require(path == STATEMENT or path in pins, f"unexpected Lean source: {path}")
    pins.update({(SCRIPTS / p).as_posix(): sha for p, sha in doc["shared"].items()})
    pins.update({"LICENSE": doc["license"], ".gitattributes": ATTRIBUTES, STATEMENT: SHEET})
    require(len(pins) == 168, "proof and example inventory")
    for path, sha in pins.items():
        require(members.get(path) == sha, f"missing or changed input: {path}")
    sheet = json.loads(read(FORMAL + "theorem-contracts.json"))
    claims = sheet["claims"]
    require(len(claims) == len({c["theorem"] for c in claims}) == len({c["id"] for c in claims}) == 67,
            "unexpected contract inventory")
    return doc, claims


def audit_receipt(lines, revision, archive_digest, members, doc, claims):
    """Check the exact ordered record. Only the final duration is variable."""
    require(len(lines) == 388, "expected 329 referee lines, 58 replay checks and one ZIP digest")
    counts = doc["declarations"]
    expected = [f"REFEREE_REVISION {revision}", "ALLOWED_AXIOMS " + " ".join(sorted(AXIOMS))]
    for name in sorted(counts):
        path = FORMAL + name + ".lean"
        expected.append(f"MODULE {name} | {path} | sha256={members[path]}")
    expected.extend(f"REFEREE_MODULE {name} {counts[name]}" for name in sorted(counts))
    expected.extend(["PASS module axiom audit | 95 modules | 1425 kernel declarations",
                     f"STATEMENT {STATEMENT} | sha256={SHEET}"])
    reports = lines[len(expected):len(expected) + 134]
    for i, claim in enumerate(claims):
        for j, name in enumerate((claim["theorem"], f"LemmaPublicationGateExpected{i}")):
            row = reports[2*i+j]
            prefix = f"{claim['id']} | {name} | axioms: "
            used = row.removeprefix(prefix)
            require(row.startswith(prefix) and (used == "none" or set(used.split(", ")) <= AXIOMS),
                    f"invalid axiom report for {name}")
    require(digest("\n".join(reports).encode()) == REPORTS, "changed axiom reports")
    require(re.fullmatch(re.escape(FINISH) + r"[0-9]+\.[0-9]s", lines[-2]), "missing replay completion")
    expected.extend([
        *reports,
        "PASS statement contracts | 67 exact theorem types",
        f"PASS proof inputs {PROOF_MAP} statement {SHEET}",
        "PASS 95 modules, 67 linked and 44 auxiliary contracts, generated tests and diagnostics",
        "PASS toolchain and nine upstream pins",
        "PASS fresh Hall and all direct upstream imports with Lean",
        f"PASS standalone Statement.lean {SHEET}",
        # replay.py prints a space after the name even for an empty count.
        *(f"PASS {test} {count}" for test, count in tests()),
        "PASS nine dependency graphs, 1425 entries, 1423 distinct names",
        *(f"PASS finite boards {k} {b['last']}" for k, b in doc["boards"].items()),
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
    require(re.fullmatch(re.escape(TAG_PREFIX) + r"-v\d+\.\d+\.\d+", args.tag), "unexpected prescribed-translates tag")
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
        read = lambda path: zipped.read(prefix + path)
        require(json.loads(read("tools/archive-scope.json")) == {"version": 2}, "wrong archive scope")
        require(all(name in members for name in (
            "problems/README.md", PROBLEM + "/paper/paper.tex", PROBLEM + "/paper/references.bib",
            PROBLEM + "/verification/audit_exact_archive.py", PROBLEM + "/verification/receipt_controls.py",
            ".github/workflows/" + TAG_PREFIX + ".yml",
        )), "missing release inputs")
        metadata = read(PROBLEM + "/CITATION.cff").decode("utf-8").splitlines()
        for key, value in (("version", args.tag.rsplit("-v", 1)[1]),
                           ("url", "https://github.com/troytsv/project-lemma/releases/tag/" + args.tag)):
            require([s.split(": ", 1)[1].strip("\"'") for s in metadata if s.startswith(key + ": ")] == [value],
                    f"incorrect CFF {key}")
        inputs = inventory(members, read)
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
                          auxiliary_contracts=44, altered_propositions=339, swapped_claims=2,
                          distinct_declaration_names=1423, board_checks=10)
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
