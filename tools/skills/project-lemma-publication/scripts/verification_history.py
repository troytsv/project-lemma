"""Index public editions without running proofs or treating a release as a proof check."""

from datetime import date
from io import BytesIO
import json
import os
from pathlib import Path
import re
import subprocess

from audit_release import PROJECT
from catalogue_inputs import validate_inventory
from verification_receipts import read_json

PUBLIC = f"https://github.com/{PROJECT}"
TAG = re.compile(r"[a-z0-9-]+-v\d+\.\d+\.\d+")
COMMIT = re.compile(r"[0-9a-f]{40}")
RUN = re.compile(re.escape(PUBLIC) + r"/actions/runs/([1-9]\d*)(?:/attempts/[1-9]\d*)?")
OBSERVED = {"number", "release_commit", "run_id", "attempt", "workflow", "event",
            "conclusion", "successful_jobs"}


def previous_receipts(root):
    """Use the committed index, never a possibly half-written copy in the working tree."""
    name = "docs/verification/history.json"
    git = ["git", "--no-replace-objects", "-C", root]
    oid = subprocess.check_output([*git, "ls-tree", "--object-only", "HEAD", "--", name]).strip()
    if not oid:  # First publication of the dashboard.
        return {}
    raw = subprocess.check_output([*git, "cat-file", "blob", oid.decode("ascii")])
    doc = json.loads(raw)
    if doc["schema"] != 1:
        raise ValueError("Unknown committed verification history")
    retained = {}
    for edition in doc["editions"]:
        if "receipt" not in edition and "sha256" not in edition:
            continue
        tag = edition["tag"]
        if tag in retained or edition.get("receipt") != f"receipts/{tag}.json":
            raise ValueError(f"Ambiguous committed receipt for {tag}")
        retained[tag] = edition["sha256"]
    return retained


def _workflow(tag):
    return f".github/workflows/{tag.rsplit('-v', 1)[0]}.yml"


def _tagged(root, tags, earlier):
    """Peel annotated and lightweight tags and read their published records in one Git call."""
    queries = []
    for tag in tags:
        ref = f"refs/tags/{tag}"
        queries.extend((ref + "^{commit}", ref + ":editions/series.json", ref + ":docs/catalogue.json"))
        if tag in earlier:
            queries.append(f"{ref}:{_workflow(tag)}")
    stream = BytesIO(subprocess.check_output(
        ["git", "-C", root, "cat-file", "--batch"], input=("\n".join(queries) + "\n").encode(),
        env=dict(os.environ, GIT_NO_LAZY_FETCH="1", GIT_NO_REPLACE_OBJECTS="1"),
    ))

    def read(tag, kind):
        header = stream.readline().decode("ascii").strip()
        if kind == "blob" and header.endswith(" missing"):
            return None, b"{}"
        fields = header.split()
        if len(fields) != 3 or fields[1] != kind or not COMMIT.fullmatch(fields[0]):
            raise ValueError(f"Missing or invalid {kind} for {tag}")
        data = stream.read(int(fields[2]))
        if stream.read(1) != b"\n":
            raise ValueError(f"Incomplete Git record for {tag}")
        return fields[0], data

    for tag in tags:
        commit, _ = read(tag, "commit")
        edition = json.loads(read(tag, "blob")[1]).get(tag)
        catalogue = json.loads(read(tag, "blob")[1]).get("papers", {})
        workflow = read(tag, "blob")[1].decode() if tag in earlier else None
        yield tag, commit, edition, catalogue, workflow


def _observed(tag, number, commit, record, workflow):
    """Check a saved successful push against the two job layouts in the early tags."""
    if (not isinstance(record, dict) or record.keys() != OBSERVED
            or record["number"] != number or record["release_commit"] != commit
            or record["workflow"] != _workflow(tag) or record["event"] != "push"
            or record["conclusion"] != "success" or not isinstance(record["successful_jobs"], dict)
            or not workflow.startswith(f"name: Problem {number} verification\n")
            or "\n  push:\n" not in workflow):
        raise ValueError(f"Invalid historical workflow for {tag}")
    names = re.findall(r"^    name: (.+)$", workflow, re.MULTILINE)
    lean = ("Lean game and axiom audits (group ${{ matrix.group }})"
            if number == "005" else "Clean Lean build and theorem audits")
    if len(names) != 3 or lean not in names or "Compile manuscript and bibliography" not in names:
        raise ValueError(f"Unknown historical jobs for {tag}")
    if number == "005":
        groups = re.findall(r"- \{group: (\d+),", workflow)
        if groups != list("1234567"):
            raise ValueError(f"Different Lean groups for {tag}")
        names.remove(lean)
        names.extend(f"Lean game and axiom audits (group {g})" for g in groups)
    jobs = record["successful_jobs"]
    run, attempt = record["run_id"], record["attempt"]
    if (sorted(jobs) != sorted(names)
            or any(type(v) is not int or v <= 0 for v in (run, attempt, *jobs.values()))
            or len(set(jobs.values())) != len(jobs)):
        raise ValueError(f"Missing or invalid historical jobs for {tag}")
    return f"{PUBLIC}/actions/runs/{run}/attempts/{attempt}"


def history(root: Path, rows: dict, releases: list[dict]) -> list[dict]:
    """Join validated release assets to explicit proof records. Unknown checks remain null."""
    validate_inventory(releases)
    families = {r["tag"].rsplit("-v", 1)[0]: n for n, r in rows.items()}
    selected = {r["tag_name"]: r for r in releases
                if not r["draft"] and not r["prerelease"] and TAG.fullmatch(r["tag_name"])}
    if len(families) != len(rows) or any(r["tag"] not in selected for r in rows.values()):
        raise ValueError("Ambiguous or missing catalogue family")

    path = root / "editions/verification/earlier-runs.json"
    earlier = read_json(path) if path.is_file() else {}
    if not isinstance(earlier, dict) or earlier.keys() - selected.keys():
        raise ValueError("Historical runs must refer to public editions")
    observed = {}
    job_ids = set()
    items = {}
    records = list(rows.items())
    for tag, commit, edition, prior, workflow in _tagged(root, selected, earlier):
        release = selected[tag]
        number = families.get(tag.rsplit("-v", 1)[0])
        target = release.get("target_commitish", "")
        if number is None or (COMMIT.fullmatch(target) and target != commit):
            raise ValueError(f"Different release identity for {tag}")
        assets = {a["name"]: a for a in release["assets"] if a["state"] == "uploaded"}
        pdf, archive = assets.get(tag + ".pdf"), assets.get(tag + "-sources.zip")
        url = f"{PUBLIC}/releases/tag/{tag}"
        download = f"{PUBLIC}/releases/download/{tag}/{tag}"
        if (not pdf or not archive or release["html_url"] != url or archive["size"] <= 0
                or pdf["browser_download_url"] != download + ".pdf"
                or archive["browser_download_url"] != download + "-sources.zip"):
            raise ValueError(f"Invalid release assets for {tag}")
        published = date.fromisoformat(release["published_at"][:10]).isoformat()
        items[tag] = dict(number=number, tag=tag, published=published,
                          release_commit=commit, release=url, pdf_sha256=pdf["digest"][7:],
                          archive=dict(url=archive["browser_download_url"], sha256=archive["digest"][7:],
                                       bytes=archive["size"]),
                          proof_revision=None, verification=None)
        if tag in earlier:
            link = _observed(tag, number, commit, earlier[tag], workflow)
            run = earlier[tag]["run_id"]
            jobs = earlier[tag]["successful_jobs"].values()
            if run in observed or job_ids.intersection(jobs):
                raise ValueError(f"Duplicate historical run for {tag}")
            observed[run] = (number, commit, link)
            job_ids.update(jobs)
            items[tag].update(proof_revision=commit, verification=link)
        if edition:
            records.append((edition["number"], dict(edition, tag=tag, release_commit=commit,
                                                    verification=edition["primary_url"])))
        records.extend(prior.items())

    runs = {}
    for number, record in records:
        item = items.get(record["tag"])
        if item is None:
            continue
        proof, link = record.get("proof_revision"), record.get("verification")
        if (number != item["number"] or record["release_commit"] != item["release_commit"]
                or record["pdf_sha256"] != item["pdf_sha256"]):
            raise ValueError(f"Conflicting edition record for {item['tag']}")
        match = RUN.fullmatch(link) if link is not None else None
        if (proof is not None and (not COMMIT.fullmatch(proof) or item["proof_revision"] not in (None, proof))
                or link is not None and (not match or item["verification"] not in (None, link))):
            raise ValueError(f"Conflicting proof record for {item['tag']}")
        if proof is None or link is None:
            continue
        identity = observed.get(int(match[1]))
        if identity and identity != (number, proof, link):
            raise ValueError(f"Conflicting historical run for {item['tag']}")
        item.update(proof_revision=proof, verification=link)
        runs.setdefault((number, proof), set()).add(link)

    # A later edition can name the earlier release commit itself as its checked proof.
    # A tag predecessor, workflow head or release note alone supplies no such evidence.
    for item in items.values():
        links = runs.get((item["number"], item["release_commit"]), set())
        if item["tag"] in earlier and links - {item["verification"]}:
            raise ValueError(f"Conflicting historical run for {item['tag']}")
        if item["verification"] is None and len(links) == 1:
            item.update(proof_revision=item["release_commit"], verification=next(iter(links)))
    return sorted(items.values(), key=lambda r: (r["number"], r["published"], r["tag"]))
