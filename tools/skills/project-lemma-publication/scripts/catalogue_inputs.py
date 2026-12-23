"""Public GET inputs for one catalogue build. Saved inputs are for reproduction only."""
from hashlib import sha256
import json
import re
import subprocess

from audit_release import API, PROJECT, fetch
from referee_evidence import has_audit_marker, verified_attempt

ACTIONS = API + "/actions/"
FORMAT = "project-lemma/catalogue-inputs/1"


def public_releases():
    page = 1
    while True:
        records = json.loads(fetch(f"{API}/releases?per_page=100&page={page}"))
        if not isinstance(records, list):
            raise ValueError("Invalid public release inventory")
        yield from records
        if len(records) < 100:
            return
        page += 1


def validate_inventory(records):
    if not isinstance(records, list) or not records:
        raise ValueError("Expected a complete public release inventory")
    seen = set()
    for release in records:
        tag = release["tag_name"]
        if tag in seen:
            raise ValueError(f"Duplicate release tag {tag}")
        seen.add(tag)
        if release["draft"] or release["prerelease"]:
            continue
        names = set()
        for asset in release["assets"]:
            name = asset["name"]
            if name in names:
                raise ValueError(f"Duplicate asset at {tag}: {name}")
            names.add(name)
            if not re.fullmatch(r"sha256:[0-9a-f]{64}", asset.get("digest") or ""):
                raise ValueError(f"Missing or invalid SHA-256 digest at {tag}: {name}")


def check_release_history(repo, records, pattern):
    """Compare both directions in a clean public checkout, including superseded editions."""
    tags = subprocess.check_output(["git", "-C", repo, "tag", "--list"], encoding="utf-8")
    expected = {t for t in tags.splitlines() if pattern.fullmatch(t)}
    supplied = {r["tag_name"] for r in records
                if not r["draft"] and not r["prerelease"] and pattern.fullmatch(r["tag_name"])}
    if not expected or supplied != expected:
        raise ValueError(f"Reconcile public release history. Missing records {sorted(expected - supplied)}, "
                         f"missing local tags {sorted(supplied - expected)}")
    for r in records:
        tag = r["tag_name"]
        if tag not in supplied:
            continue
        required = {tag + ".pdf", tag + "-sources.zip", "SHA256SUMS.txt"}
        if tag == "cover-40-12-2-v2.0.0":
            required = {tag + ".pdf", tag + "-sources.zip", "FINAL-SHA256SUMS.txt",
                        tag + "-verification-supplement.zip", "problem-002-local-review-v2.0.0.zip"}
        uploaded = {a["name"] for a in r["assets"] if a["state"] == "uploaded"}
        if not required <= uploaded:
            raise ValueError(f"Missing published assets for {tag}: {sorted(required - uploaded)}")


class Inputs:
    """No global cache. Online runs always refresh release and workflow listings."""

    def __init__(self, records, *, saved=None):
        validate_inventory(records)
        self.releases = records
        self.offline = saved is not None
        self.actions = {} if saved is None else saved

    @classmethod
    def read(cls, path, expected):
        data = path.read_bytes()
        if sha256(data).hexdigest() != expected:
            raise ValueError("Catalogue input SHA-256 mismatch")
        saved = json.loads(data)
        if saved.get("format") != FORMAT or not isinstance(saved.get("actions"), dict):
            raise ValueError("Invalid catalogue input snapshot")
        return cls(saved["releases"], saved=saved["actions"])

    def save(self, path):
        data = json.dumps({"format": FORMAT, "releases": self.releases, "actions": self.actions},
                          sort_keys=True, separators=(",", ":")).encode()
        with path.open("xb") as stream:
            stream.write(data)
        return sha256(data).hexdigest()

    def tagged_audit(self, repo, number, filename, revision):
        """Only claim verification of the tagged source. Ignore unrelated runs on main."""
        path = ".github/workflows/" + filename
        if not has_audit_marker(repo, revision, path):
            raise ValueError(f"Missing audit marker at {revision}:{path}")
        url = f"{ACTIONS}workflows/{filename}/runs?head_sha={revision}&status=success&per_page=100"
        for run in self.actions_get(url)["workflow_runs"]:
            if run["head_sha"] != revision:
                continue
            attempt = f"{run['id']}/attempts/{run['run_attempt']}"
            jobs = self.actions_get(f"{ACTIONS}runs/{attempt}/jobs?per_page=100")
            if jobs["total_count"] != len(jobs["jobs"]):
                raise ValueError(f"Incomplete job list for {attempt}")
            if verified_attempt(number, revision, path, run, jobs["jobs"]):
                receipt = f"https://github.com/{PROJECT}/actions/runs/{attempt}"
                main = None
                if run.get("head_branch") == "main" and subprocess.run(
                        ["git", "-C", repo, "merge-base", "--is-ancestor", revision, "HEAD"],
                        capture_output=True).returncode == 0:
                    main = revision, receipt, run["run_started_at"]
                return receipt, main
        raise ValueError(f"Missing proof receipt for {number} at {revision}")

    def actions_get(self, url):
        key = url.removeprefix(ACTIONS)
        if url == key or not re.fullmatch(
                r"workflows/[a-z0-9-]+\.yml/runs\?(?:branch=main|head_sha=[a-f0-9]{40})"
                r"&status=success&per_page=(?:20|100)|runs/\d+/attempts/\d+/jobs\?per_page=100", key):
            raise ValueError(f"Unexpected Actions request: {url}")
        if key not in self.actions:
            if self.offline:
                raise ValueError(f"Missing offline Actions evidence: {key}")
            self.actions[key] = json.loads(fetch(url))
        attempt = re.fullmatch(r"runs/(\d+)/attempts/(\d+)/jobs\?per_page=100", key)
        if attempt:
            for job in self.actions[key]["jobs"]:
                if (job["run_id"], job.get("run_attempt")) != tuple(map(int, attempt.groups())):
                    raise ValueError(f"Wrong run or attempt in Actions response: {key}")
        return self.actions[key]
