"""Verify an existing public release with anonymous GET requests and local Git reads."""
import argparse
import hashlib
import io
import json
import posixpath
import re
import subprocess
import tarfile
import tempfile
import zipfile
from pathlib import Path
from urllib.request import Request, urlopen

PROJECT = "troytsv/project-lemma"
API = "https://api.github.com/repos/" + PROJECT
PROBLEM_002 = "problems/002-cover-40-12-2"
PIN_ONLY_PROBLEMS = {
    "problems/003-four-point-restricted-sums",
    "problems/004-sparse-critical-sumsets",
    "problems/006-nut-graphs-order-19n",
    "problems/007-dihedral-difference-bases",
    "problems/008-petersen-gap-labellings",
    "problems/009-zebra-paths",
    "problems/010-latin-rectangle-imbalance",
}
PROBLEM_001_FORMAL = "problems/001-mills-number-14/formal/"


def fetch(url):
    request = Request(url, headers={"User-Agent": "Project-Lemma-publication-audit"})
    with urlopen(request, timeout=90) as response:
        return response.read()


def check(ok, message):
    if not ok:
        raise ValueError(message)


def related_guides(tree, entries, problem):
    """Check one hop of ordinary inline README links in the tagged paper."""
    guides = set()
    for path in entries:
        if not (path.startswith(problem + "/") and path.endswith(".md")):
            continue
        text = tree.extractfile(entries[path]).read().decode()
        for link in re.findall(r"\]\(([^)\s]+)\)", text):
            target = re.split(r"[?#]", link, maxsplit=1)[0]
            if target.startswith("../") and target.endswith("/README.md"):
                name = posixpath.normpath(posixpath.join(posixpath.dirname(path), target))
                if re.fullmatch(r"problems/\d{3,}-[a-z0-9-]+(?:/[a-z0-9-]+)*/README\.md", name):
                    guides.add(name)
    return guides


def verify_archive(archive, git_tree, commit, problem, tag, paper):
    prefix = tag + "/"
    with zipfile.ZipFile(archive) as bundle, tarfile.open(git_tree) as tree:
        check(bundle.comment == commit.encode(), "source ZIP commit mismatch")
        entries = {m.name: m for m in tree if m.isfile()}
        include_upstream = problem == PROBLEM_002 and (
            PROBLEM_002 + "/formal/theorem-contracts.json" in entries
        )
        pin_files = {PROBLEM_001_FORMAL + name for name in (
            "lean-toolchain", "lakefile.toml", "lake-manifest.json"
        )} if problem in PIN_ONLY_PROBLEMS else set()
        files = {name: entry for name, entry in entries.items()
                 if (not name.startswith("problems/") or name.startswith(problem + "/")
                     or name == "problems/README.md" or name in pin_files
                     or (include_upstream and name.startswith(PROBLEM_001_FORMAL)))}
        marker = "tools/archive-scope.json"
        if marker in entries:
            check(json.load(tree.extractfile(entries[marker])) == {"version": 2},
                  "unknown release archive scope")
            files = {name: entry for name, entry in files.items() if not name.startswith("docs/papers/")}
            required = related_guides(tree, entries, problem) | pin_files | {"problems/README.md"}
            if problem == PROBLEM_002:
                required.update({"docs/papers/002/Statement.lean", "docs/papers/002/proof-map.tex",
                                 "docs/papers/002/proof-map.pdf"})
            check(required <= entries.keys(), "missing archive inputs in tagged tree")
            files.update((path, entries[path]) for path in required)
        names = bundle.namelist()
        check(len(names) == len(files) and set(names) == {prefix + n for n in files},
              "source ZIP file list differs from the tagged tree")
        for name, entry in files.items():
            check(bundle.read(prefix + name) == tree.extractfile(entry).read(), "mismatched file: " + name)
        check(bundle.read(prefix + problem + "/paper/paper.pdf") == paper, "PDF differs from source ZIP")


def audit(args):
    def git(*parts):
        return subprocess.check_output(["git", "-C", str(args.repo), *parts]).decode().strip()

    check(re.fullmatch(r"\d{3,}-[a-z0-9]+(?:-[a-z0-9]+)*", args.problem), "invalid problem")
    check(re.fullmatch(r"[a-z0-9-]+-v\d+\.\d+\.\d+", args.tag), "invalid version tag")
    check(re.fullmatch(r"[a-zA-Z0-9_-]+\.ya?ml", args.workflow), "expected workflow filename")
    tag = args.tag
    problem = "problems/" + args.problem
    sha = git("rev-parse", "--verify", "refs/tags/" + tag + "^{commit}")
    check(json.loads(fetch(API + "/commits/" + tag))["sha"] == sha, "public tag differs from local tag")
    release = json.loads(fetch(API + "/releases/tags/" + tag))
    check(release["tag_name"] == tag and not release["draft"], "missing public release")
    names = {tag + ".pdf", tag + "-sources.zip", "SHA256SUMS.txt"}
    assets = {a["name"]: a for a in release["assets"]}
    check(names <= assets.keys(), "missing release asset")
    contents, hashes = {}, {}
    for name in sorted(names):
        asset = assets[name]
        url = "https://github.com/" + PROJECT + "/releases/download/" + tag + "/" + name
        check(asset["browser_download_url"] == url, "unexpected asset URL")
        contents[name] = fetch(url)
        hashes[name] = hashlib.sha256(contents[name]).hexdigest()
        check(asset["size"] == len(contents[name]), "asset length mismatch")
        check(asset["digest"] == "sha256:" + hashes[name], "GitHub digest mismatch: " + name)
    expected = {f"{hashes[n]}  {n}" for n in names - {"SHA256SUMS.txt"}}
    lines = contents["SHA256SUMS.txt"].decode("ascii").splitlines()
    check(len(lines) == 2 and set(lines) == expected, "SHA256SUMS.txt differs")
    with tempfile.TemporaryDirectory() as temp:
        tree = Path(temp) / "source.tar"
        subprocess.run(["git", "-C", str(args.repo), "archive", "--format=tar",
                        "--output", str(tree), sha], check=True)
        verify_archive(io.BytesIO(contents[tag + "-sources.zip"]), tree, sha, problem, tag,
                       contents[tag + ".pdf"])
    runs = json.loads(fetch(f"{API}/actions/workflows/{args.workflow}/runs?head_sha={sha}&per_page=100"))
    candidates = [r for r in runs["workflow_runs"] if r["head_sha"] == sha and r["event"] in ("push","workflow_dispatch")]
    check(candidates, "no branch or manual workflow run for this exact commit")
    run = max(candidates, key=lambda r: (r["run_number"], r["run_attempt"]))
    check(run["conclusion"] == "success", "latest matching workflow did not pass: " + run["html_url"])
    jobs = json.loads(fetch(run["jobs_url"] + "?per_page=100"))
    statuses = {j["name"]: j["conclusion"] for j in jobs["jobs"]}
    check(jobs["total_count"] == len(jobs["jobs"]), "job list incomplete")
    check(all(statuses.get(name) == "success" for name in args.require_job),
          "a required job was absent, skipped or failed")
    return {"tag": tag, "commit": sha, "release": release["html_url"], "sha256": hashes,
            "workflow": run["html_url"], "jobs": statuses}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--repo", type=Path, default=Path.cwd())
    for option in ("problem", "tag", "workflow"):
        parser.add_argument("--" + option, required=True)
    parser.add_argument("--require-job", action="append", required=True, help="Repeat for every required job")
    print(json.dumps(audit(parser.parse_args()), indent=2))
