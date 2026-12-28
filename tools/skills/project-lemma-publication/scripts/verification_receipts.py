"""Assemble receipts from the catalogue's exact release and proof inputs, without replaying Lean."""
from hashlib import sha256
import json
from pathlib import Path
import re
import subprocess

from audit_release import PROJECT
from catalogue_inputs import ACTIONS, proof_attempt
from referee_statements import contract_inventory
from verification_inputs import checks
from verification_material import SERIES, _git, material
from verification_supplements import DIGEST, REV, TAG, attach, evidence_link, fields, paired, require

PUBLIC = "https://github.com/" + PROJECT
REVIEW = {"ai", "external-ai", "human", "peer"}
KERNEL = {"lean", "lean-replay", "second-partial", "second-full", "unknown"}
PROSE = {"build", "kernel", "controls", "scope", "outside", "review"}
NOTE = PROSE | {"tag", "contract_sha256", "build_kind", "kernel_kind",
                "controls_kind", "control_count", "review_kinds", "sources"}
BLOB = re.compile(re.escape(PUBLIC) + r"/blob/([0-9a-f]{40})/([\w./-]+)")
PRIVATE = re.compile(r"(?i)://|file:|[a-z]:/|\\|(?:^|[/ ])(?:tmp|home|users|\.codex)/|[\x00-\x1f\x7f]")


def encode(value):
    return (json.dumps(value, ensure_ascii=False, indent=2, sort_keys=True) + "\n").encode()


def _unique(pairs):
    obj = dict(pairs)
    if len(obj) != len(pairs):
        raise ValueError("Duplicate field in a verification record")
    return obj


def read_json(path):
    return json.loads(path.read_bytes(), object_pairs_hook=_unique)


def validate_note(note, tag, inventory, supplemental):
    """Fail closed on a stale assessment or a discrepancy between evidence and status."""
    if not isinstance(note, dict) or set(note) != NOTE:
        raise ValueError(f"Wrong assessment fields for {tag}")
    if note["tag"] != tag or note["contract_sha256"] != inventory:
        raise ValueError(f"Review the scope of the new edition {tag} against its own inventory")
    for key in PROSE:
        text = note[key]
        if not isinstance(text, str) or not text.strip() or PRIVATE.search(text):
            raise ValueError(f"Missing or unsafe {key} text for {tag}")
    kinds = note["review_kinds"]
    if (not isinstance(kinds, list) or not set(kinds) <= REVIEW or len(kinds) != len(set(kinds))
            or note["kernel_kind"] not in KERNEL
            or note["build_kind"] not in {"fresh", "supplemental", "documented", "unknown"}
            or (note["build_kind"] == "supplemental") != supplemental):
        raise ValueError(f"Unsupported evidence category for {tag}")
    count = note["control_count"]
    if (note["controls_kind"] not in {"observed", "unknown"}
            or count is not None and (type(count) is not int or count <= 0
                                      or note["controls_kind"] != "observed")):
        raise ValueError(f"Unsubstantiated negative-test count for {tag}")
    links = note["sources"]
    if (not isinstance(links, list) or not links or len(links) != len(set(links))
            or not any(BLOB.fullmatch(url) for url in links)):
        raise ValueError(f"Missing primary evidence for {tag}")
    for url in links:
        if ".." in url or not (BLOB.fullmatch(url) or evidence_link(url)):
            raise ValueError(f"Unrecognized evidence link for {tag}")


def check_sources(root, receipts):
    for record in receipts:
        folder = "/".join(record["contracts"]["path"].split("/")[:2])
        revisions = (record["release_commit"], record["proof_revision"])
        sources = record["evidence"]["sources"]
        # The PDF reader checks edition text even when the Lean proof is unchanged.
        reader = f"{PUBLIC}/blob/{record['release_commit']}/{folder}/paper/readback.py"
        if any(url.endswith("/paper/readback.py") and url != reader for url in sources):
            raise ValueError(f"Use {reader} as the PDF reader for {record['tag']}")
        if not any(url.startswith(f"{PUBLIC}/blob/{rev}/{folder}/")
                   for url in sources for rev in revisions):
            raise ValueError(f"Missing evidence from the cited paper for {record['tag']}")
    objects = sorted({f"{m[1]}:{m[2]}" for record in receipts
                      for url in record["evidence"]["sources"] if (m := BLOB.fullmatch(url))})
    result = subprocess.check_output(
        ["git", "--no-replace-objects", "-C", root, "cat-file", "--batch-check=%(objecttype)"],
        input="".join(path + "\n" for path in objects).encode())
    if result.splitlines() != [b"blob"] * len(objects):
        raise ValueError("Missing pinned verification source. Check the Git history.")


def _attempt(inputs, legacy, ref, proof, number):
    """Verify the successful attempt, including the separate workflow revision for 002."""
    run_id, attempt = ref["run_id"], ref["attempt"]
    result = ref["proof_workflow_result"]
    supplement = result["supplemental"] if result else None
    workflow = ref["tag"].rsplit("-v", 1)[0]
    expected = proof
    if supplement:
        workflow = "problem-002-frozen-replay"
        expected = supplement["workflow_head"]
        if (result["proof_revision"] != proof or supplement["run_id"] != run_id
                or supplement["conclusion"] != "success" or not ref["tag"].startswith("cover-40-12-2-v")):
            raise ValueError("Different supplemental proof or run")
    if str(run_id) in legacy:
        saved = legacy[str(run_id)]
        run, jobs = saved["run"], saved["jobs"]
        repositories = run["repository"], run["head_repository"]
        if supplement and (len(jobs) != len(supplement["job_ids"])
                           or {j["name"]: j["id"] for j in jobs} != supplement["job_ids"]):
            raise ValueError("Different supplemental job identity")
    else:
        # An editorial release may reach this point without calling tagged_audit.
        matches = [r for page in inputs.actions.values() for r in page.get("workflow_runs", ())
                   if (r["id"], r["run_attempt"]) == (run_id, attempt)]
        if matches:
            run = matches[0]
        else:
            # A later editorial release can cite a previous attempt.
            run = inputs.actions_get(f"{ACTIONS}runs/{run_id}/attempts/{attempt}")
        repositories = run["repository"]["full_name"], run["head_repository"]["full_name"]
        listing = inputs.actions_get(f"{ACTIONS}runs/{run_id}/attempts/{attempt}/jobs?per_page=100")
        jobs = listing["jobs"]
        if len(jobs) != listing["total_count"] or any(
                (j["run_id"], j["run_attempt"], j["head_sha"], j["status"]) !=
                (run_id, attempt, expected, "completed") for j in jobs):
            raise ValueError(f"Incomplete or mismatched jobs for {run_id}")
        if not proof_attempt(number, proof, f".github/workflows/{workflow}.yml", run, jobs):
            raise ValueError(f"Missing required proof audit for {ref['tag']}")
    if (repositories != (PROJECT, PROJECT) or run["id"] != run_id
            or run["run_attempt"] != (attempt or 1) or run["head_sha"] != expected
            or run["status"] != "completed" or run["conclusion"] != "success"
            or run["path"] != f".github/workflows/{workflow}.yml"
            or not jobs or len({j["id"] for j in jobs}) != len(jobs)
            or any(type(j["id"]) is not int or j["id"] < 1 or j["conclusion"] != "success"
                   or PRIVATE.search(j["name"]) for j in jobs)):
        raise ValueError(f"Unverified GitHub run or jobs for {ref['tag']}")
    key = f"{run_id}/attempts/{run['run_attempt']}"
    return {"url": f"{PUBLIC}/actions/runs/{key}", "run_id": run_id,
            "attempt": run["run_attempt"], "workflow_commit": expected,
            "workflow": run["path"], "conclusion": run["conclusion"],
            "jobs": [{k: j[k] for k in ("id", "name", "conclusion")}
                     for j in sorted(jobs, key=lambda j: j["id"])]}


def assemble(root, rows, releases, inputs):
    """Use each tag once. Neither paper number nor contract ID alone identifies a proof."""
    source = root / "editions/verification"
    legacy = read_json(source / "legacy-attempts.json")
    published = {r["tag_name"]: r for r in releases}
    if len(published) != len(releases) or len({r["tag"] for r in rows.values()}) != len(rows):
        raise ValueError("Duplicate release or paper tag")
    receipts = {}
    for n, row in sorted(rows.items()):
        tag = row["tag"]
        release = published[tag]
        asset, = [a for a in release["assets"] if a["name"] == tag + "-sources.zip"]
        archive = {"url": asset["browser_download_url"], "bytes": asset["size"],
                   "sha256": asset["digest"].removeprefix("sha256:")}
        package = material(root, dict(row, number=n, archive=archive))
        ref = checks(root, n, tag, row["proof_revision"], row["release_commit"],
                     proof_link=row["verification"])
        path = source / (tag + ".json")
        if not path.is_file():
            raise ValueError(f"Missing {path}. Run verification_receipts.py --prepare {tag} "
                             "and complete its scope and evidence fields.")
        note = read_json(path)
        validate_note(note, tag, package["contracts"]["sha256"], bool(ref["proof_workflow_result"]))
        proof = package["proof_revision"]
        receipts[n] = {"schema": 1, "number": n, "published": row["published"], **package,
                       "basis": "same-commit" if proof == row["release_commit"] else "earlier-proof",
                       "hosted": _attempt(inputs, legacy, ref, proof, n), "records": ref, "evidence": note}
        attach(root, receipts[n], read_json, PRIVATE)
    check_sources(root, receipts.values())
    return receipts


def _tagged(tag, git):
    if not TAG.fullmatch(tag):
        raise ValueError("Expected a release tag, such as number-chomp-v1.0.1")

    commit = git("rev-parse", "--verify", f"refs/tags/{tag}^{{commit}}").decode().strip()
    slug = tag.rsplit("-v", 1)[0]
    if slug == "mills-14":
        slug = "mills-number-14"
    folders = git("ls-tree", "-d", "--name-only", commit + ":problems").decode().splitlines()
    matches = [s for s in folders if re.fullmatch(r"\d{3,}-" + re.escape(slug), s)]
    if len(matches) != 1:
        raise ValueError(f"Missing or ambiguous problem directory for {tag}")
    folder = Path("problems") / matches[0]
    inventory = contract_inventory(folder).as_posix()
    digest = sha256(git("cat-file", "blob", f"{commit}:{inventory}")).hexdigest()
    return commit, folder, inventory, digest


def bind_review(root, tag, export, audit):
    """Create the paired review once, using the saved audit_release.py result and local tag."""
    def git(*args):
        return _git(root, *args)

    fields(export, "pdf_sha256 review")
    commit, folder, inventory, digest = _tagged(tag, git)
    require(audit["tag"] == tag and audit["commit"] == commit
            and audit["release"] == f"{PUBLIC}/releases/tag/{tag}", "Different release audit")
    pdf = sha256(git("cat-file", "blob", f"{commit}:{folder.as_posix()}/paper/paper.pdf")).hexdigest()
    hashes = audit["sha256"]
    archive = hashes[tag + "-sources.zip"]
    sums = f"{pdf}  {tag}.pdf\n{archive}  {tag}-sources.zip\n".encode()
    require(pdf == export["pdf_sha256"] == hashes[tag + ".pdf"], "Different final PDF")
    require(DIGEST.fullmatch(archive) and sha256(sums).hexdigest() == hashes["SHA256SUMS.txt"],
            "Different source ZIP or release checksums")

    series = json.loads(git("cat-file", "blob", f"{commit}:{SERIES}"), object_pairs_hook=_unique)
    entry = series.get(tag)
    require(entry == read_json(root / SERIES).get(tag), "Changed edition record")
    proof = commit
    if entry is not None:
        proof = entry["proof_revision"]
        require(REV.fullmatch(proof) and entry["folder"] == folder.as_posix()
                and entry["pdf_sha256"] == pdf and entry["inventory"] == inventory
                and entry["inventory_sha256"] == digest
                and sha256(git("cat-file", "blob", f"{proof}:{inventory}")).hexdigest() == digest,
                "Different proof or contract inventory")

    record = dict(tag=tag, release_commit=commit, proof_revision=proof, contract_sha256=digest,
                  pdf_sha256=pdf, archive_sha256=archive, review=paired(export["review"], export))
    directory = root.resolve() / "editions/verification/supplements"
    require(directory.resolve() == directory, "Redirected supplement directory")
    directory.mkdir(exist_ok=True)
    path = directory / (tag + ".json")
    with path.open("xb") as out:
        out.write(encode(record))
    return path


def prepare(root, tag):
    """Bind the editor's six short assessments to an immutable release before generation."""
    def git(*args):
        return subprocess.check_output(["git", "--no-replace-objects", "-C", root, *args])

    commit, folder, _, digest = _tagged(tag, git)
    candidates = ["PUBLICATION.md", "formal/README.md", "README.md"]
    paths = [(folder / name).as_posix() for name in candidates]
    present = git("ls-tree", "-r", "--name-only", commit, "--", *paths).decode().splitlines()
    note = dict(tag=tag, contract_sha256=digest, scope="", outside="", build="", kernel="",
                controls="", review="", build_kind="unknown", kernel_kind="unknown",
                controls_kind="unknown", control_count=None, review_kinds=[],
                sources=[f"{PUBLIC}/blob/{commit}/{p}" for p in paths if p in present])
    path = root / "editions/verification" / (tag + ".json")
    with path.open("xb") as out:
        out.write(encode(note))
    return path


if __name__ == "__main__":
    import argparse

    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--repo", type=Path, default=Path.cwd())
    action = parser.add_mutually_exclusive_group(required=True)
    action.add_argument("--prepare", metavar="TAG",
                        help="create the public assessment draft once for this tag")
    action.add_argument("--bind-review", metavar="TAG", help="create a new paired supplement once")
    parser.add_argument("--review", type=Path, help="public review export with the final PDF digest")
    parser.add_argument("--audit", type=Path, help="saved audit_release.py JSON for this release")
    args = parser.parse_args()
    if args.prepare:
        if args.review or args.audit:
            parser.error("--review and --audit are only for --bind-review")
        print("Complete the scope and evidence fields in", prepare(args.repo, args.prepare))
    else:
        if not args.review or not args.audit:
            parser.error("--bind-review requires --review and --audit")
        try:
            print(bind_review(args.repo, args.bind_review, read_json(args.review), read_json(args.audit)))
        except (KeyError, OSError, ValueError, TypeError, subprocess.CalledProcessError) as error:
            parser.exit(1, f"Cannot bind review. {error}\n")
