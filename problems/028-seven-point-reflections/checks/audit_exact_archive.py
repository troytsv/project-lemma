"""Check a packaged 028 Git snapshot and optionally match its Lean receipt."""

import argparse
import hashlib
import io
import json
from pathlib import Path, PurePosixPath
import re
import subprocess
import sys
import tempfile
import zipfile


PROBLEM = "problems/028-seven-point-reflections"
SCRIPTS = Path("tools/skills/project-lemma-publication/scripts")
AXIOMS = {"Classical.choice", "Quot.sound", "propext"}
STATEMENT = f"{PROBLEM}/Statement.lean"
CONTRACTS = f"{PROBLEM}/formal/theorem-contracts.json"
FORMAL = f"{PROBLEM}/formal/"
HEX = r"[0-9a-f]{64}"


def require(condition, message):
    if not condition:
        raise ValueError(message)


def digest(data):
    return hashlib.sha256(data).hexdigest()


def audit_receipt(lines, revision, archive_digest, members, claims):
    def exact(prefix, expected):
        require([line for line in lines if line.startswith(prefix)] == [expected],
                f"missing, duplicate or mismatched receipt line: {expected}")

    def rows(prefix, pattern):
        result = []
        for line in lines:
            if line.startswith(prefix):
                match = re.fullmatch(pattern, line)
                require(match is not None, f"invalid receipt line: {line}")
                result.append(match.groups())
        return result

    exact("REFEREE_REVISION ", f"REFEREE_REVISION {revision}")
    exact("REPLAY_SOURCE_ZIP_SHA256 ", f"REPLAY_SOURCE_ZIP_SHA256 {archive_digest}")
    exact("ALLOWED_AXIOMS ", "ALLOWED_AXIOMS " + " ".join(sorted(AXIOMS)))
    exact("STATEMENT ", f"STATEMENT {STATEMENT} | sha256={members[STATEMENT]}")
    exact("PASS statement contracts | ", f"PASS statement contracts | {len(claims)} exact theorem types")

    expected = {}
    for path, sha in members.items():
        if path.startswith(FORMAL) and path.endswith(".lean"):
            relative = PurePosixPath(path.removeprefix(FORMAL))
            if any(part.startswith(".") for part in relative.parts):
                continue
            name = ".".join(relative.with_suffix("").parts)
            require(name not in expected, f"duplicate source module: {name}")
            expected[name] = (name, path, sha)
    require(len(expected) == 184 and len(claims) == 31, "incomplete source or statement inventory")
    modules = rows("MODULE ", rf"MODULE (\S+) \| (\S+) \| sha256=({HEX})")
    require(sorted(modules) == sorted(expected.values()), "receipt module sources differ from ZIP")
    kernel = rows("REFEREE_MODULE ", r"REFEREE_MODULE (\S+) (\d+)")
    require(sorted(name for name, _ in kernel) == sorted(expected), "incomplete kernel declaration coverage")
    total = sum(int(count) for _, count in kernel)
    exact("PASS module axiom audit | ",
          f"PASS module axiom audit | {len(expected)} modules | {total} kernel declarations")

    expected_reports = []
    for index, claim in enumerate(claims):
        expected_reports.extend((
            (claim["id"], claim["theorem"]),
            (claim["id"], f"LemmaPublicationGateExpected{index}"),
        ))
    reports = [re.fullmatch(r"(\S+) \| (\S+) \| axioms: (.+)", line) for line in lines]
    reports = [match.groups() for match in reports if match]
    require(sorted((claim, theorem) for claim, theorem, _ in reports) == sorted(expected_reports),
            "receipt theorem and statement axiom reports differ from archive contract inventory")
    require(all(axioms == "none" or set(axioms.split(", ")) <= AXIOMS for _, _, axioms in reports),
            "invalid axioms in receipt")
    return len(expected), len(claims), total


def verify(args):
    sys.path.insert(0, str(args.repo.resolve() / SCRIPTS))
    from audit_release import verify_archive

    require(re.fullmatch(r"[0-9a-f]{40}", args.revision), "expected a full commit SHA")
    require(re.fullmatch(r"seven-point-reflections-v\d+\.\d+\.\d+", args.tag), "unexpected 028 tag")
    paper = args.assets / (args.tag + ".pdf")
    archive = args.assets / (args.tag + "-sources.zip")
    paper_bytes = paper.read_bytes()
    archive_bytes = archive.read_bytes()
    sha = digest(archive_bytes)
    manifest = (args.assets / "SHA256SUMS.txt").read_text(encoding="ascii").splitlines()
    require(sorted(manifest) == sorted((f"{sha}  {archive.name}", f"{digest(paper_bytes)}  {paper.name}")),
            "SHA256SUMS does not match these assets")

    with tempfile.TemporaryDirectory(prefix="git-tree-", dir=args.scratch.resolve() if args.scratch else None) as temp:
        tree = Path(temp) / "snapshot.tar"
        subprocess.run(["git", "-C", args.repo, "archive", "--format=tar", "--output", tree,
                        args.revision], check=True)
        verify_archive(io.BytesIO(archive_bytes), tree, args.revision, PROBLEM, args.tag, paper_bytes)
    with zipfile.ZipFile(io.BytesIO(archive_bytes)) as zipped:
        prefix = args.tag + "/"
        members = {name.removeprefix(prefix): digest(zipped.read(name)) for name in zipped.namelist()}
        for path in members:
            if path.startswith(FORMAL):
                relative = path.removeprefix(FORMAL)
                require(not (relative.startswith(".lake/") or relative.endswith((".olean", ".ilean", ".ir"))
                             or ".olean." in relative), f"prebuilt Lean output in source ZIP: {path}")
        claims = json.loads(zipped.read(prefix + CONTRACTS))["claims"]
        result = {
            "revision": args.revision,
            "source_zip_sha256": sha,
            "normalized_member_sha256": digest(json.dumps(members, sort_keys=True).encode("ascii")),
            "entries": len(members),
            "pdf_sha256": digest(paper_bytes),
        }
        if args.receipt:
            lines = args.receipt.read_text(encoding="utf-8").splitlines()
            modules, count, declarations = audit_receipt(lines, args.revision, sha, members, claims)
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
    parser.add_argument("--scratch", type=Path, help="parent directory for a transient Git tar archive")
    parser.add_argument("--extract", type=Path, help="fresh parent directory for the exact ZIP")
    parser.add_argument("--receipt", type=Path, help="authoritative referee receipt from the selected run/attempt")
    try:
        verify(parser.parse_args())
    except (OSError, ValueError, subprocess.CalledProcessError, zipfile.BadZipFile) as exc:
        parser.exit(1, f"Archive verification failed: {exc}\n")
