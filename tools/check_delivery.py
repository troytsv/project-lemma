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
from catalogue_check import Page, verify_site
from catalogue_inputs import public_releases, validate_inventory
from paper_pages import PUBLIC, SITE, git, validated_edition

EDITION_TAG = re.compile(r"([a-z0-9-]+)-v(\d+\.\d+\.\d+)")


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
    require(EDITION_TAG.fullmatch(tag), "invalid tag")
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
    match = EDITION_TAG.fullmatch(tag)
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


def verify_dashboard(docs, rows, *, live=False):
    """Bind current and retained receipts to their own editions."""
    base = SITE + "verification/"

    def read(name):
        data = (docs / "verification" / name).read_bytes()
        if live:
            url = base if name == "index.html" else base + name
            require(fetch(url) == data, f"stale verification/{name}")
        return data

    def document(name, data):
        obj = json.loads(data)
        require(isinstance(obj, dict) and type(obj.get("schema")) is int and obj["schema"] == 1,
                f"invalid verification schema in {name}")
        return obj

    def receipt(edition):
        tag = edition["tag"]
        name = f"receipts/{tag}.json"
        require(edition.get("receipt") == name, f"wrong receipt path for {tag}")
        raw = read(name)
        require(hashlib.sha256(raw).hexdigest() == edition.get("sha256"), f"wrong digest for {name}")
        record = document(name, raw)
        keys = ("number", "tag", "release_commit", "pdf_sha256", "archive", "published")
        require(all(k in edition and record.get(k) == edition[k] for k in keys), f"wrong edition in {name}")
        links = record.get("links")
        require(isinstance(links, dict)
                and links.get("release") == edition.get("release") == f"{PUBLIC}/releases/tag/{tag}"
                and links.get("pdf") == f"{PUBLIC}/releases/download/{tag}/{tag}.pdf",
                f"wrong release or PDF link in {name}")
        for key, source in (("proof_revision", record), ("verification", links)):
            if edition.get(key) is not None:
                require(source.get(key) == edition[key], f"wrong {key} in {name}")
        return record

    def version(tag):
        match = isinstance(tag, str) and EDITION_TAG.fullmatch(tag)
        require(match, f"invalid verification tag {tag}")
        return match[1], tuple(map(int, match[2].split(".")))

    require(Page(base, read("index.html")).canonical == base, "wrong verification canonical URL")
    for name in ("register.css", "filter.js"):
        require(read(name).strip(), f"empty verification/{name}")
    index = document("index.json", read("index.json"))
    require(isinstance(index.get("papers"), list) and index.get("history") == "history.json",
            "invalid verification index")
    raw = read("history.json")
    require(hashlib.sha256(raw).hexdigest() == index.get("history_sha256"), "wrong history digest")
    history = document("history.json", raw).get("editions")
    require(isinstance(history, list), "invalid verification history")
    editions = {}
    for edition in history:
        require(isinstance(edition, dict), "invalid release record")
        tag, number = edition.get("tag"), edition.get("number")
        family, revision = version(tag)
        require(tag not in editions and isinstance(number, str) and number in rows,
                f"unknown or repeated edition {tag}")
        expected, latest = version(rows[number]["tag"])
        require(family == expected and revision <= latest, f"edition {tag} disagrees with the current catalogue")
        editions[tag] = edition
        # A retained file still needs its history entry even if both references were removed.
        if tag != rows[number]["tag"] and ("receipt" in edition or "sha256" in edition
                                          or (docs / "verification/receipts" / f"{tag}.json").is_file()):
            receipt(edition)

    remaining = set(rows)
    for entry in index["papers"]:
        number = entry.get("number") if isinstance(entry, dict) else None
        require(isinstance(number, str) and number in remaining,
                f"unknown or repeated verification paper {number}")
        remaining.remove(number)
        item = rows[number]
        tag = item["tag"]
        current = editions.get(tag)
        fields = ("published", "release", "pdf_sha256", "verification", "release_commit", "proof_revision")
        require(current and current["number"] == number and all(current.get(k) == item[k] for k in fields),
                f"wrong or missing release history for {number}")
        record = receipt(current)
        require(entry.get("receipt") == current["receipt"] and entry.get("sha256") == current["sha256"]
                and all(entry.get(k) == item[k] for k in ("tag", "title", "release_commit", "proof_revision")),
                f"wrong verification receipt for {number}")
        links = ("article", "release", "pdf", "proof", "statement", "verification")
        require(isinstance(record.get("links"), dict) and all(record["links"].get(k) == item[k] for k in links)
                and all(record.get(k) == item[k] for k in ("title", "published", "proof_revision")),
                f"wrong edition or proof links for {number}")
        contracts = record.get("contracts")
        require(isinstance(contracts, dict) and isinstance(contracts.get("additional", []), list),
                f"invalid inventories for {number}")
        count = 0
        names = set()
        for group in [contracts, *contracts.get("additional", [])]:
            claims = group.get("claims") if isinstance(group, dict) else None
            require(isinstance(claims, list) and claims, f"missing statements for {number}")
            for claim in claims:
                name = claim.get("theorem") if isinstance(claim, dict) else None
                require(isinstance(name, str) and name and name not in names,
                        f"missing or repeated target for {number}")
                names.add(name)
            count += len(claims)
        require(type(entry.get("statements")) is int and entry["statements"] == count,
                f"wrong statement count for {number}")
    require(not remaining, f"missing verification papers {sorted(remaining)}")
    return editions


def verify_release_assets(editions, releases):
    """Compare every edition with the public release listing already fetched for the catalogue."""
    published = {r["tag_name"]: r for r in releases
                 if not r["draft"] and not r["prerelease"] and EDITION_TAG.fullmatch(r["tag_name"])}
    require(published.keys() == editions.keys(), "changed release history")
    for tag, edition in editions.items():
        release = published[tag]
        target = release.get("target_commitish", "")
        require(edition.get("published") == release["published_at"][:10]
                and edition.get("release") == release["html_url"] == f"{PUBLIC}/releases/tag/{tag}"
                and (not re.fullmatch("[0-9a-f]{40}", target) or target == edition.get("release_commit")),
                f"changed release metadata for {tag}")
        assets = {a["name"]: a for a in release["assets"] if a["state"] == "uploaded"}
        pdf, source = assets.get(tag + ".pdf"), assets.get(tag + "-sources.zip")
        url = f"{PUBLIC}/releases/download/{tag}/{tag}"
        require(pdf and pdf["browser_download_url"] == url + ".pdf"
                and edition.get("pdf_sha256") == pdf["digest"].removeprefix("sha256:")
                and source and source["browser_download_url"] == url + "-sources.zip"
                and edition.get("archive") == {"url": source["browser_download_url"],
                                               "bytes": source["size"],
                                               "sha256": source["digest"].removeprefix("sha256:")},
                f"changed release assets for {tag}")


def verify_catalogue(live=False):
    docs = ROOT / "docs"
    rows = verify_site(docs)
    paths = {p.parent.name for p in docs.glob("papers/[0-9][0-9][0-9]/index.html")}
    require(set(rows) == paths, "missing or extra paper route")
    editions = verify_dashboard(docs, rows, live=live)
    if live:
        # Never trust an offline capture to certify present delivery.
        from public_pages import latest_versions
        records = list(public_releases())
        validate_inventory(records)
        verify_release_assets(editions, records)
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
    parser.add_argument("--catalogue", action="store_true",
                        help="Check current articles, dashboard and receipts against their tags")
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
