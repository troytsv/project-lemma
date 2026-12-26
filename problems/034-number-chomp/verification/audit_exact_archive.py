"""Check the 034 release archive against Git and its optional Lean audit receipt."""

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


PROBLEM = "problems/034-number-chomp"
SCRIPTS = Path("tools/skills/project-lemma-publication/scripts")
FORMAL = f"{PROBLEM}/formal/"
STATEMENT = f"{PROBLEM}/Statement.lean"
CONTRACTS = FORMAL + "theorem-contracts.json"
AXIOMS = {"Classical.choice", "Quot.sound", "propext"}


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

    expected = {}
    for path, sha in members.items():
        if path.startswith(FORMAL) and path.endswith(".lean"):
            name = path.removeprefix(FORMAL).removesuffix(".lean")
            require(re.fullmatch(r"[A-Za-z_][A-Za-z_0-9']*", name), f"unexpected module path: {path}")
            expected[name] = (name, path, sha)
    modules = rows("MODULE ", r"MODULE (\S+) \| (\S+) \| sha256=([0-9a-f]{64})")
    require(sorted(modules) == sorted(expected.values()), "receipt module sources differ from ZIP")
    kernel = list(rows("REFEREE_MODULE ", r"REFEREE_MODULE (\S+) (\d+)"))
    require(sorted(name for name, _ in kernel) == sorted(expected), "incomplete kernel declaration coverage")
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
    require(re.fullmatch(r"number-chomp-v\d+\.\d+\.\d+", args.tag), "unexpected 034 tag")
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
            if path.startswith(FORMAL):
                require("/.lake/" not in path and not path.endswith((".olean", ".ilean", ".ir"))
                        and ".olean." not in path, f"prebuilt Lean output in source ZIP: {path}")
        required = {STATEMENT, CONTRACTS, FORMAL + "replay.py", FORMAL + "WarpTable.lean",
                    FORMAL + "lean-toolchain", PROBLEM + "/verification/verify.py"}
        require(required <= members.keys(), f"incomplete source ZIP: {sorted(required - members.keys())}")
        citation = zipped.read(prefix + PROBLEM + "/CITATION.cff").decode("utf-8")
        for key, value in (("version", args.tag.rsplit("-v", 1)[1]),
                           ("url", "https://github.com/troytsv/project-lemma/releases/tag/" + args.tag)):
            fields = re.findall(rf"^{key}:[ \t]*(.+)$", citation, re.M)
            require([s.strip().strip("\"'") for s in fields] == [value], f"CITATION.cff {key} mismatch")
        claims = json.loads(zipped.read(prefix + CONTRACTS))["claims"]
        require(any(c["theorem"] == "Chomp.Loom.table_winner" for c in claims),
                "missing unrestricted winner contract")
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
    parser.add_argument("--scratch", type=Path, help="parent directory for a temporary Git tar archive")
    parser.add_argument("--extract", type=Path, help="fresh parent directory for the exact ZIP")
    parser.add_argument("--receipt", type=Path, help="referee receipt from the selected run and attempt")
    try:
        verify(parser.parse_args())
    except (OSError, KeyError, ValueError, subprocess.CalledProcessError, zipfile.BadZipFile) as exc:
        parser.exit(1, f"Archive verification failed: {exc}\n")
