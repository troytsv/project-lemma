"""Check a post-release receipt against immutable evidence and optional live delivery."""
import argparse
import hashlib
import json
from pathlib import Path
import re
import sys
from types import SimpleNamespace

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "tools/skills/project-lemma-publication/scripts"))
from audit_release import API, audit, fetch
from paper_pages import PUBLIC, SITE, git, validated_edition


def require(ok, message):
    if not ok:
        raise ValueError(message)


# The 002 recovery workflow checked out the frozen proof in a separate job directory.
# Its own commit therefore differs from the revision whose statements it verified.
RECEIPT_002 = "382ac7357bb92f755ce1ee0817340e00c87335f79abe1d602e6d3b8af5691480"


def verify_proof_run(row, sha, run):
    require(run["conclusion"] == "success", "prior proof did not pass")
    if row["number"] != "002" or row["primary_url"] != PUBLIC + "/actions/runs/46665682010":
        require(run["head_sha"] == row["proof_revision"], "different proof revision")
        return

    path = "problems/002-cover-40-12-2/hosted-exact-source-receipt.json"
    raw = git(ROOT, "show", f"{sha}:{path}")
    require(hashlib.sha256(raw).hexdigest() == RECEIPT_002, "different 002 verification record")
    receipt = json.loads(raw)
    job = receipt["supplemental_workflow"]
    require(receipt["status"] == "verified" and job["conclusion"] == "success"
            and receipt["release_revision"] == row["proof_revision"]
            and job["audited_contracts"] == row["contracts"]
            and job["hashed_gate_inputs"]["theorem-contracts.json"] == row["inventory_sha256"]
            and run["id"] == job["run_id"] and run["head_sha"] == job["workflow_head"]
            and run["path"] == ".github/workflows/problem-002-frozen-replay.yml",
            "wrong supplemental verification for the frozen 002 proof")


def verify(record, *, assets=None, live=False):
    tag = record["tag"]
    require(re.fullmatch(r"[a-z0-9-]+-v\d+\.\d+\.\d+", tag), "invalid tag")
    sha = git(ROOT, "rev-parse", f"refs/tags/{tag}^{{commit}}").decode().strip()
    row = validated_edition(ROOT, tag)
    require(row and record["commit"] == sha, "wrong edition or release commit")
    require(record["release"] == f"{PUBLIC}/releases/tag/{tag}", "wrong release")
    proof = record["proof"]
    keys = ("proof_revision", "contracts", "primary_url", "inventory_sha256")
    require(proof == {k: row[k] for k in keys}, "different proof evidence")
    for commit in (sha, row["proof_revision"]):
        data = git(ROOT, "show", f'{commit}:{row["inventory"]}')
        require(hashlib.sha256(data).hexdigest() == row["inventory_sha256"]
                and len(json.loads(data)["claims"]) == row["contracts"], "contract drift")
    url = SITE + "papers/" + row["number"] + "/"
    require(record["url"] == url, "wrong paper URL")
    hashes = record["sha256"]
    require(set(hashes) == {tag + ".pdf", tag + "-sources.zip", "SHA256SUMS.txt"}
            and hashes[tag + ".pdf"] == row["pdf_sha256"], "wrong asset list or PDF")
    for name, digest in hashes.items():
        require(re.fullmatch("[a-f0-9]{64}", digest), "invalid SHA256")
        if assets:
            require(hashlib.sha256((assets / name).read_bytes()).hexdigest() == digest, name)
    jobs = record["jobs"]
    passed = [key for key, value in jobs.items() if value == "success"]
    require(passed and set(jobs.values()) <= {"success", "skipped"}, "unresolved job")
    if live:
        args = SimpleNamespace(repo=ROOT, problem=Path(row["folder"]).name,
                               workflow=record["build"], tag=tag, require_job=passed)
        result = audit(args)
        require(all(result[key] == record[key] for key in result), "public release drift")
        meta = json.loads(fetch(API + "/releases/tags/" + tag))
        require(meta["published_at"] == record["published_at"], "wrong release date")
        path = proof["primary_url"].removeprefix(PUBLIC + "/actions/runs/")
        require(re.fullmatch(r"\d+(/attempts/\d+)?", path), "invalid proof run")
        run = json.loads(fetch(API + "/actions/runs/" + path))
        verify_proof_run(row, sha, run)
        html = fetch(url).decode()
        require(record["release"] in html and proof["primary_url"] in html, "stale article")
        require(hashlib.sha256(fetch(url + "paper.pdf")).hexdigest() == row["pdf_sha256"],
                "wrong deployed PDF")
    return tag, sha


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("receipt", type=Path)
    parser.add_argument("--assets", type=Path)
    parser.add_argument("--live", action="store_true", help="Check the current edition after deployment")
    args = parser.parse_args()
    print(*verify(json.loads(args.receipt.read_bytes()), assets=args.assets, live=args.live))
