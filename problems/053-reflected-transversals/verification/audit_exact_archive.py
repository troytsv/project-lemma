"""Compare the reflected-transversals release ZIP with Git and check a complete hosted replay offline.

Use the trusted candidate checkout for this reader, never scripts from a downloaded log bundle.
"""
import argparse
import hashlib
import io
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile
import zipfile

PROBLEM = "problems/053-reflected-transversals"
TITLE = "Reflected weights for transversals and total domination"
TAG_PREFIX = "reflected-transversals"
WORKFLOW = ".github/workflows/" + TAG_PREFIX + ".yml"
FORMAL = PROBLEM + "/formal/"
SCRIPTS = Path("tools/skills/project-lemma-publication/scripts")
# Pin all manifest rows except the problem README and optional credits.
# The complete manifest and both readers must also match the Git tree and ZIP.
PROOF_MANIFEST = "d3544ec9163f60b1580d8d258af59420765909eb2a9945f2d8ec37dadd960f36"
# The 128-file handoff includes hosted_replay.py and excludes this reader.
PROOF_TRANSFER = "e1681cfdd53fde42fb5608b301695c3cdf7aa2e7399a14ac00a5feb035766328"
HOSTED_READER = "2c4bc174feeca1027db069ab3751705ced81cdc10d2c5991ceda249c07d356c0"
READERS = {f"{PROBLEM}/verification/{name}.py" for name in ("audit_exact_archive", "hosted_replay")}
REPORT_LINES = {
    "joint/Levels1": 10, "joint/Levels2": 10, "joint/Levels3": 9,
    "joint/Changed1": 5, "joint/Changed2": 5, "joint/Changed3": 5,
    "joint/Changed4": 5, "joint/Changed5": 5, "joint/Changed6": 4,
}
REJECTIONS = {"reader/WrongCoefficient": 6, "reader/WrongSize": 8, "reader/WrongComplement": 6}
TESTS = ("joint/Inventory", *REPORT_LINES, "reader/Client", *REJECTIONS)
JOBS = {
    "Reflected transversal examples and verification inputs": [
        "Check out the exact revision",
        "Check the finite examples and proof inventory",
        "Check the release PDF, edition and printed verification link",
    ],
    "Compile manuscript and bibliography": [
        "Check out the exact revision",
        "Extract the manuscript from the checked release sources",
        "Rebuild the manuscript and check citations",
        "Upload the exact release PDF, source ZIP and checksums",
    ],
    "Clean Lean build and theorem audits": [
        "Check out the exact revision",
        "Download the candidate assets",
        "Verify and extract the exact source archive",
        "Install the pinned Lean release",
        "Fetch only the pinned library dependencies",
        "Test all imports in an empty project and repeat the physical checks",
        "Rebuild all proof modules and check the statements and axioms",
        "Referee proof audit passed",
        "Upload the referee audit",
        "Preserve diagnostic measurements",
    ],
}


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
        for base in (FORMAL, PROBLEM + "/verification/"):
            require(not path.casefold().startswith(base) or path.startswith(base), f"shadow directory: {path}")
        if path.startswith(FORMAL):
            require("/.lake/" not in path.lower() and not re.search(r"\.(olean|ilean|ir)(\.|$)", path, re.I),
                    f"prebuilt Lean output in source ZIP: {path}")
        members[path] = digest(zipped.read(info))
    for path in seen:
        require(all(p.as_posix() not in seen for p in Path(path).parents), f"file used as directory: {path}")
    return members


def inventory(members, read, root):
    manifest = PROBLEM + "/MANIFEST.sha256"
    data = read(manifest)
    rows = data.decode().splitlines()
    require(all(re.fullmatch(r"[0-9a-f]{64}  [^\r\n]+", line) for line in rows), "invalid manifest format")
    pins = {line[66:]: line[:64] for line in rows}
    guide = PROBLEM + "/README.md"
    require(guide in pins and len(rows) == len(pins) and list(pins) == sorted(pins)
            and data == ("\n".join(rows) + "\n").encode(), "missing guide or noncanonical inventory")
    credit = PROBLEM + "/CREDITS.md"
    require((credit in members) == (credit in pins), "missing or unexpected credit pin")
    fixed = {PROBLEM + "/" + path for path in (".gitattributes", "Statement.lean",
                                              "verification/.gitattributes")}
    need = {PROBLEM + "/" + path for path in (
        "CITATION.cff", "GUIDE.md", "PRIORITY.md", "paper/paper.tex", "paper/references.bib",
        "paper/paper.pdf", "verification/README.md", "verification/examples.py",
    )}
    require((fixed | need) <= pins.keys() and all(p.startswith(PROBLEM + "/") for p in pins),
            "missing article, verification inputs or foreign path")
    base = "".join(line + "\n" for line in rows if line[66:] not in (guide, credit))
    require(all(re.fullmatch("[0-9a-f]{64}", pin) for pin in (PROOF_MANIFEST, PROOF_TRANSFER, HOSTED_READER)),
            "missing proof, transfer or hosted reader digest")
    require(digest(base.encode()) == PROOF_MANIFEST, "wrong proof companion manifest")
    require(read(WORKFLOW).decode().splitlines().count(f"  PROOF_MANIFEST_053: '{PROOF_MANIFEST}'") == 1,
            "workflow proof digest mismatch")
    for path, expected in pins.items():
        require(members[path] == expected, f"changed input {path}")
    extra = {p for p in members if p.startswith((FORMAL, PROBLEM + "/verification/"))}
    require(extra - pins.keys() == READERS, "unrecognized proof or verification files")
    # Reconstruct the handoff from actual member bytes, in repository path order.
    # The outer article manifest omits both archive readers to avoid self-reference.
    paths = (fixed | extra) - {PROBLEM + "/verification/audit_exact_archive.py"}
    transfer = "".join(f"{members[p]}  {p}\n" for p in sorted(paths))
    require(sum(p.startswith(FORMAL) for p in paths) == 122, "wrong formal inventory")
    require(len(paths) == 128 and digest(transfer.encode()) == PROOF_TRANSFER
            and members[PROBLEM + "/verification/hosted_replay.py"] == HOSTED_READER,
            "wrong reflected-transversals proof package or hosted reader")
    # The local programs and proof inventory used to interpret the logs must
    # match this exact tree. Directory contents in the log bundle are data.
    for name in set(pins) | READERS | {manifest, WORKFLOW, (SCRIPTS / "audit_release.py").as_posix(),
                                      (SCRIPTS / "referee_evidence.py").as_posix()}:
        require(digest((root / name).read_bytes()) == members[name], f"local checkout differs at {name}")


def article_inputs(members, read):
    """Match both catalogue entries to the guide. The caller compares this
    title with CITATION.cff, already fixed by the proof companion digest.
    """
    heading = read(PROBLEM + "/README.md").decode().splitlines()[0]
    title = heading.removeprefix("# ")
    require(heading == "# " + TITLE, "wrong reflected-transversals title")
    guides = ("PRIORITY.md", "solution/PRIORITY.md", "REFERENCES.md")
    require(any(PROBLEM + "/" + p in members and read(PROBLEM + "/" + p).strip() for p in guides),
            "missing prior work for the public article")
    # public_pages.catalogue reads the numbered table from the tag itself.
    for index, local in (("problems/README.md", PROBLEM.removeprefix("problems/")), ("README.md", PROBLEM)):
        rows = re.findall(r"^\| \[053 · (.+?)\]\(([^)]+)\) \| (.+?) \| .+? \|$", read(index).decode(), re.M)
        tagged = "https://github.com/troytsv/project-lemma/blob/" + TAG_PREFIX + "-v1.0.0/"
        require(len(rows) == 1 and rows[0][0] == title and rows[0][2].strip()
                and rows[0][1] in (local + "/README.md", tagged + PROBLEM + "/README.md"),
                f"missing or mismatched 053 row in {index}")
    return title


def document(path):
    def unique(pairs):
        obj = dict(pairs)
        require(len(obj) == len(pairs), f"duplicate key in {path.name}")
        return obj
    require(path.is_file() and not path.is_symlink(), f"missing or linked {path.name}")
    return json.loads(path.read_bytes(), object_pairs_hook=unique)


def identity(obj, run_id, attempt_id, key):
    return (type(obj[key]) is int and type(obj["run_attempt"]) is int
            and (obj[key], obj["run_attempt"]) == (run_id, attempt_id))


def attempt(folder, revision, run_id, attempt_id):
    from referee_evidence import verified_attempt
    run = document(folder / "run.json")
    obj = document(folder / "jobs.json")
    jobs = obj["jobs"]
    require(identity(run, run_id, attempt_id, "id")
            and run["name"] == "Problem 053 verification" and run["event"] in ("push", "workflow_dispatch")
            and run["repository"]["full_name"] == "troytsv/project-lemma"
            and run["head_branch"] in ("main", "release/" + TAG_PREFIX)
            and verified_attempt("053", revision, WORKFLOW, run, jobs), "wrong or failed attempt")
    require(type(obj["total_count"]) is int and len(jobs) == obj["total_count"] == len(JOBS)
            and {j["name"] for j in jobs} == JOBS.keys()
            and all(type(j["id"]) is int and j["id"] > 0 for j in jobs)
            and len({j["id"] for j in jobs}) == len(jobs), "incomplete or repeated job")
    for job in jobs:
        name = job["name"]
        require(job["head_sha"] == revision and identity(job, run_id, attempt_id, "run_id")
                and job["workflow_name"] == run["name"] and job["labels"] == ["ubuntu-24.04"]
                and job["status"] == "completed" and job["conclusion"] == "success"
                and job["head_branch"] == run["head_branch"], f"wrong job {name}")
        steps = job["steps"]
        numbers = [s["number"] for s in steps]
        require(all(type(n) is int and n > 0 for n in numbers) and numbers == sorted(set(numbers))
                and [s["name"] for s in steps if s["name"] in JOBS[name]] == JOBS[name]
                and all(s["status"] == "completed" and s["conclusion"] == "success" for s in steps),
                f"missing, reordered or unsuccessful steps in {name}")


def encoded(data):
    return (json.dumps(data, sort_keys=True) + "\n").encode()


def hosted(folder, result, tag, saved):
    sys.path.insert(0, str(Path(__file__).resolve().parent))
    import hosted_replay as reader
    require(reader.read(folder / "candidate-source.json") == encoded(result), "source audit mismatch")
    revision = result["revision"]
    context, = reader.lines(folder / "hosted-context.txt")
    m = re.fullmatch(revision + r" ([1-9]\d*) ([1-9]\d*)", context)
    require(m, "wrong run context")
    run, trial = map(int, m.groups())
    if saved is None:
        require(os.environ.get("GITHUB_ACTIONS") == "true"
                and os.environ.get("GITHUB_EVENT_NAME") in ("push", "workflow_dispatch")
                and os.environ.get("GITHUB_REF") in ("refs/heads/main", "refs/heads/release/" + TAG_PREFIX)
                and [os.environ[k] for k in ("GITHUB_SHA", "GITHUB_RUN_ID", "GITHUB_RUN_ATTEMPT")]
                == context.split() and os.environ["EXPECTED_SOURCE"] == result["source_zip_sha256"],
                "hosted revision, attempt or artifact mismatch")
    else:
        attempt(saved, revision, run, trial)
    require(tuple(reader.checks.TASKS) == TESTS and tuple(reader.checks.NEGATIVE) == tuple(REJECTIONS),
            "wrong test programs or negative controls")
    inspected = reader.inspect(folder, revision, tag)
    for key, count in (("modules", 88), ("artifacts", 108), ("kernel_declarations", 803),
                       ("distinct_names", 803), ("exact_contracts", 29), ("programs", len(TESTS))):
        require(type(inspected[key]) is int and inspected[key] == count, f"wrong audited count: {key}")
    require(encoded(inspected["changes"]) == encoded({"kernel": 29, "direct": 3}), "wrong changes")
    summary = document(folder / "proof/receipt.json")["summary"]
    totals = [summary[k] for k in ("occurrences", "names", "theorems", "upstream", "copies")]
    require(encoded(totals) == encoded([803, 803, 683, 1215, 0]), "wrong kernel audit totals")
    for path, count in (("preflight.log", 12), ("probe.log", 13), ("imports/examples.log", 8),
                        ("proof/examples.log", 8), ("proof/referee.log", 297),
                        ("referee-audit.txt", 239), ("lean-replay.log", 430)):
        require(len(reader.lines(folder / path)) == count, f"wrong transcript length: {path}")
    # Retain every compilation log and the outer stderr stream even when empty.
    reader.read(folder / "lean-errors.log", reader.EMPTY)
    compiled = folder / "proof/compilation"
    expected = {name + ".log" for name in document(reader.FORMAL / "sources.json")["order"]}
    require(len(expected) == 88 and not compiled.is_symlink()
            and {p.name for p in compiled.iterdir()} == expected, "wrong compilation logs")
    for name in expected:
        reader.read(compiled / name, reader.EMPTY)
    checks = folder / "proof/checks"
    lengths = {**REPORT_LINES, "reader/Client": 0, **REJECTIONS}
    for name in TESTS:
        data = reader.read(checks / (name + ".log"))
        require(b"\r" not in data and (not data or data.endswith(b"\n")), f"non-Linux test log {name}")
        if name in lengths:
            require(data.count(b"\n") == lengths[name], f"wrong report length: {name}")
    checked = dict(result, run_id=run, run_attempt=trial, **inspected)
    if saved is not None:
        require(reader.read(folder / "candidate-audit.json") == encoded(checked), "hosted audit does not match")
    return checked


def verify(args):
    require(re.fullmatch(r"[0-9a-f]{40}", args.revision), "expected a full commit SHA")
    require(args.tag == TAG_PREFIX + "-v1.0.0", "unexpected reflected-transversals tag")
    root = Path(__file__).resolve().parents[3]
    require(root == args.repo.resolve(), "use the reader from the exact checkout")
    require(not args.attempt or args.evidence, "--attempt requires --evidence")
    require(not args.extract or not args.evidence, "separate extraction from hosted evidence checks")
    sys.path.insert(0, str(root / SCRIPTS))
    from audit_release import verify_archive

    paper = args.assets / (args.tag + ".pdf")
    archive = args.assets / (args.tag + "-sources.zip")
    require({p.name for p in args.assets.iterdir()} == {paper.name, archive.name, "SHA256SUMS.txt"}
            and not any(p.is_symlink() for p in args.assets.iterdir()), "wrong release assets")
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
            PROBLEM + "/Statement.lean", FORMAL + "theorem-contracts.json", *READERS, WORKFLOW,
        )), "missing release inputs")
        inventory(members, read, root)
        metadata = read(PROBLEM + "/CITATION.cff").decode("utf-8").splitlines()
        for key, value in (("title", article_inputs(members, read)),
                           ("version", args.tag.rsplit("-v", 1)[1]),
                           ("date-released", "2027-01-01"),
                           ("url", "https://github.com/troytsv/project-lemma/releases/tag/" + args.tag)):
            require([s.split(": ", 1)[1].strip("\"'") for s in metadata if s.startswith(key + ": ")] == [value],
                    f"incorrect CFF {key}")
        result = {
            "revision": args.revision,
            "proof_manifest_sha256": PROOF_MANIFEST,
            "statement_sha256": members[PROBLEM + "/Statement.lean"],
            "guide_sha256": members[PROBLEM + "/README.md"],
            "companion_sha256": members[PROBLEM + "/MANIFEST.sha256"],
            "workflow_sha256": members[WORKFLOW],
            "reader_sha256": {name: members[name] for name in sorted(READERS)},
            "source_zip_sha256": sha,
            "normalized_member_sha256": digest(json.dumps(members, sort_keys=True).encode("ascii")),
            "entries": len(members),
            "pdf_sha256": digest(paper_bytes),
        }
        if args.evidence:
            result = hosted(args.evidence, result, args.tag, args.attempt)
        if args.extract:
            args.extract.mkdir(parents=True)
            zipped.extractall(args.extract)
    sys.stdout.buffer.write(encoded(result))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__, allow_abbrev=False)
    parser.add_argument("--repo", type=Path, required=True)
    parser.add_argument("--revision", required=True)
    parser.add_argument("--tag", required=True)
    parser.add_argument("--assets", type=Path, required=True)
    parser.add_argument("--scratch", type=Path, help="parent directory for a transient Git tar archive")
    parser.add_argument("--extract", type=Path, help="fresh parent directory for the exact ZIP")
    parser.add_argument("--evidence", type=Path, help="runner temp or extracted referee-audit artifact")
    parser.add_argument("--attempt", type=Path, help="downloaded run.json and exact-attempt jobs.json for offline checking")
    try:
        verify(parser.parse_args())
    except (OSError, KeyError, TypeError, IndexError, StopIteration, ValueError,
            subprocess.CalledProcessError, zipfile.BadZipFile) as exc:
        parser.exit(1, f"Archive verification failed: {exc}\n")
