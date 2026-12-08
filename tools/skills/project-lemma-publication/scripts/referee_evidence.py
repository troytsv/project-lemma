"""Find positive evidence for the *tagged* referee gate in public GitHub check results."""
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


def referee_receipt(repo, number, revision, filename):
    workflow = f".github/workflows/{filename}"
    tagged = subprocess.run(["git", "-C", repo, "show", f"{revision}:{workflow}"], capture_output=True)
    if tagged.returncode or MARKER.encode() not in tagged.stdout:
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
