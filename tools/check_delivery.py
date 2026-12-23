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
from catalogue_check import verify_site
from catalogue_inputs import public_releases, validate_inventory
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


def verify_article(number, item):
    """Resolve release and proof independently of the generated article and working manuscript."""
    tag = item["tag"]
    match = re.fullmatch(r"([a-z0-9-]+)-v(\d+\.\d+\.\d+)", tag)
    require(match and match[2] == item["version"], "invalid edition tag")
    folder = "problems/" + number + "-" + ("mills-number-14" if match[1] == "mills-14" else match[1])
    sha = git(ROOT, "rev-parse", f"refs/tags/{tag}^{{commit}}").decode().strip()
    require(sha == item["release_commit"] and item["release"] == PUBLIC + "/releases/tag/" + tag,
            "wrong release identity")
    pdf = git(ROOT, "show", f"{sha}:{folder}/paper/paper.pdf")
    require(hashlib.sha256(pdf).hexdigest() == item["pdf_sha256"]
            and item["pdf"] == f"{PUBLIC}/releases/download/{tag}/{tag}.pdf", "wrong PDF")
    row = validated_edition(ROOT, tag)
    proof = row["proof_revision"] if row else sha
    require(proof == item["proof_revision"], "wrong proof revision")
    statement = (SITE + "papers/002/Statement.lean" if number == "002"
                 else f"{PUBLIC}/blob/{tag if row else sha}/{folder}/Statement.lean")
    require(item["statement"] == statement, "wrong statement")
    if number == "002":
        contract = "docs/papers/002/Statement.lean"
        require((ROOT / contract).read_bytes() == git(ROOT, "show", f"{sha}:{contract}"),
                "different 002 public contract")
    if row:
        require(row["number"] == number and row["folder"] == folder
                and row["proof_url"] == item["proof"] and row["primary_url"] == item["verification"]
                and row["pdf_sha256"] == item["pdf_sha256"], "different edition evidence")
        for revision in (sha, proof):
            raw = git(ROOT, "show", f'{revision}:{row["inventory"]}')
            require(hashlib.sha256(raw).hexdigest() == row["inventory_sha256"], "proof inventory differs")
    else:
        key = "v" + item["version"] + ".github.release"
        receipt = ROOT / "editions/receipts" / Path(folder).name / key / "outcome.json"
        if not receipt.exists():
            receipt = ROOT / folder / "publication-actions" / key / "outcome.json"
        outcome = json.loads(receipt.read_bytes())
        tokens = {word.strip(".,()[]") for word in outcome["evidence"].split()}
        require(item["proof"] == f"{PUBLIC}/tree/{tag}/{folder}/formal"
                and re.fullmatch(re.escape(PUBLIC) + r"/actions/runs/\d+/attempts/\d+", item["verification"])
                and outcome["key"] == key and outcome["outcome"] == "confirmed"
                and {item["verification"], item["release"], sha} <= tokens
                and any(word.split("T")[0] == item["published"] for word in tokens),
                "missing confirmed tag and exact run attempt")
    return row


def verify_catalogue(live=False):
    docs = ROOT / "docs"
    rows = verify_site(docs)
    paths = {p.parent.name for p in docs.glob("papers/[0-9][0-9][0-9]/index.html")}
    require(set(rows) == paths, "missing or extra paper route")
    published = {}
    if live:
        # Never trust an offline capture to certify present delivery.
        from public_pages import latest_versions
        records = list(public_releases())
        validate_inventory(records)
        published = {r["tag_name"]: r for r in latest_versions(records)}
        require(set(published) == {r["tag"] for r in rows.values()}, "changed release list")
        for name in ("index.html", "topics/index.html", "journal.css", "catalogue.json", "papers.bib"):
            require(fetch(SITE + name.removesuffix("index.html")) == (docs / name).read_bytes(),
                    f"stale {name}")
    registered = 0
    for n, item in rows.items():
        try:
            row = verify_article(n, item)
            registered += int(row is not None)
            if live:
                meta = published[item["tag"]]
                require(meta["published_at"][:10] == item["published"] and
                        any(a["state"] == "uploaded" and a["browser_download_url"] == item["pdf"] and
                            a["digest"] == "sha256:" + item["pdf_sha256"] for a in meta["assets"]),
                        "changed release date or asset")
                run_path = item["verification"].removeprefix(PUBLIC + "/actions/runs/")
                require(re.fullmatch(r"\d+(/attempts/\d+)?", run_path), "invalid proof URL")
                run = json.loads(fetch(API + "/actions/runs/" + run_path))
                requested = run_path.split("/")
                require(run["id"] == int(requested[0]) and
                        (len(requested) == 1 or run["run_attempt"] == int(requested[-1])),
                        "different workflow run or attempt")
                if not row:
                    require(run["path"] == ".github/workflows/" + item["tag"].rsplit("-v", 1)[0] + ".yml",
                            "wrong verification workflow")
                verify_proof_run(row or {"number": n, "proof_revision": item["release_commit"]},
                                 item["release_commit"], run)
                for name in ("index.html", "paper.pdf", "source.txt", "citation.bib"):
                    url = item["article"] + ("" if name == "index.html" else name)
                    require(fetch(url) == (docs / "papers" / n / name).read_bytes(), f"stale {name}")
        except ValueError as error:
            raise ValueError(f"Paper {n}: {error}") from error
    return len(rows), registered


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("receipt", type=Path, nargs="?")
    parser.add_argument("--catalogue", action="store_true", help="Check all current articles against their tags")
    parser.add_argument("--assets", type=Path)
    parser.add_argument("--live", action="store_true", help="Check the current edition after deployment")
    args = parser.parse_args()
    if args.catalogue:
        if args.receipt or args.assets:
            parser.error("Supply either --catalogue or a single delivery receipt")
        count, registered = verify_catalogue(args.live)
        print(f"{count} editions checked ({registered} registered, {count - registered} direct releases).")
    elif args.receipt:
        print(*verify(json.loads(args.receipt.read_bytes()), assets=args.assets, live=args.live))
    else:
        parser.error("Expected a receipt or --catalogue")
