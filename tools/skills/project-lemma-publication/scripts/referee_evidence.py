"""Find positive evidence for the proof audit in public GitHub check results."""
import json
import subprocess

from audit_release import API, PROJECT, fetch

MARKER = "Referee proof audit passed"


def required_jobs(number):
    if number == "005":
        return {f"Lean game and axiom audits (group {i})" for i in range(1, 8)}
    if number == "002":
        return {"Clean Lean build and end-to-end theorem gate"}
    return {"Clean Lean build and theorem audits"}


def verified_attempt(number, sha, workflow, run, jobs):
    if (run.get("head_sha") != sha or run.get("status") != "completed"
            or run.get("conclusion") != "success" or run.get("path") != workflow
            or run.get("event") not in {"push", "workflow_dispatch"}
            or (run.get("head_repository") or {}).get("full_name") != PROJECT):
        return False
    names = set()
    for job in jobs:
        if job["name"] not in required_jobs(number):
            continue
        markers = [s for s in job["steps"] if s["name"] == MARKER]
        if (job["name"] in names or job["head_sha"] != sha or job["run_id"] != run["id"]
                or job["status"] != "completed" or job["conclusion"] != "success"
                or len(markers) != 1 or markers[0]["conclusion"] != "success"):
            return False
        names.add(job["name"])
    return names == required_jobs(number)


def has_audit_marker(repo, sha, workflow):
    checked = subprocess.run(["git", "-C", repo, "show", f"{sha}:{workflow}"], capture_output=True)
    return checked.returncode == 0 and MARKER.encode() in checked.stdout


def main_receipt(repo, number, filename):
    if number == "002":
        # This paper's independently verified release has a different, per-contract gate.
        return None
    workflow = f".github/workflows/{filename}"
    url = f"{API}/actions/workflows/{filename}/runs?branch=main&status=success&per_page=20"
    for run in json.loads(fetch(url))["workflow_runs"]:
        sha = run["head_sha"]
        if run.get("head_branch") != "main":
            continue
        ancestor = subprocess.run(["git", "-C", repo, "merge-base", "--is-ancestor", sha, "HEAD"],
                                  capture_output=True)
        if ancestor.returncode:
            continue
        if not has_audit_marker(repo, sha, workflow):
            continue
        attempt = f"{run['id']}/attempts/{run['run_attempt']}"
        response = json.loads(fetch(f"{API}/actions/runs/{attempt}/jobs?per_page=100"))
        if len(response["jobs"]) != response["total_count"]:
            raise ValueError(f"Incomplete audit job inventory for {attempt}")
        if verified_attempt(number, sha, workflow, run, response["jobs"]):
            return sha, f"https://github.com/{PROJECT}/actions/runs/{attempt}", run["run_started_at"]
    return None


def referee_receipt(repo, number, revision, filename):
    workflow = f".github/workflows/{filename}"
    if not has_audit_marker(repo, revision, workflow):
        return None  # Historical verification used the paper's earlier release gate.
    url = f"{API}/actions/workflows/{filename}/runs?head_sha={revision}&status=success&per_page=100"
    for run in json.loads(fetch(url))["workflow_runs"]:
        if run["head_sha"] != revision:
            continue
        attempt = f"{run['id']}/attempts/{run['run_attempt']}"
        response = json.loads(fetch(f"{API}/actions/runs/{attempt}/jobs?per_page=100"))
        if len(response["jobs"]) != response["total_count"]:
            raise ValueError(f"Incomplete referee job inventory for {attempt}")
        if verified_attempt(number, revision, workflow, run, response["jobs"]):
            return f"https://github.com/{PROJECT}/actions/runs/{attempt}"
    return None
