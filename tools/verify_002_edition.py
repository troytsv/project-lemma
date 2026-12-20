"""Reproduce the editorial checks at cover-40-12-2-v2.0.4 without invoking Lean."""
import argparse
import json
import os
from hashlib import sha256
from pathlib import Path
import re
import subprocess
import sys
import tempfile

from verify_compact import PACKAGING
from verify_series import TOOLS, git, require, selected, tree

BASE = "1cb3864d326d2e9cbc1a8fc6efd8d535aaf12fb6"
PRIOR = "a7c26300fd39412d0680d2f9af8941a2a9190a9f"
PREDECESSOR = "cover-40-12-2-v2.0.3"
TAG = "cover-40-12-2-v2.0.4"
PDF = "39a75b6e763f17547c35e35304a543cb0ef074d1463499ebe811f0eadc99f3c9"
FOLDER = "problems/002-cover-40-12-2/"


def file_at(rev, path):
    return git("show", rev + ":" + FOLDER + path)


def edition():
    require(git("rev-parse", "refs/tags/" + PREDECESSOR + "^{commit}").decode().strip() == PRIOR,
            "Predecessor moved")
    register = json.loads(git("show", BASE + ":editions/series.json"))
    row = dict(register[PREDECESSOR], predecessor=PREDECESSOR, version="2.0.4", pages=14, pdf_sha256=PDF)
    require(json.loads(git("show", "HEAD:editions/series.json")) == {**register, TAG: row},
            "Unexpected proof or edition reference")
    return row


def proof(row):
    head, prior, base = tree("HEAD"), tree(PRIOR), tree(BASE)
    frozen = row["proof_revision"]
    expected = selected(tree(frozen), "002", row)
    require(len(expected) == 605 and sum(p.endswith(".lean") for p in expected) == 385,
            "Unexpected proof scope")
    for files in (prior, base, head):
        require(selected(files, "002", row) == expected, "Changed proof input")
    for p in PACKAGING | {"docs/papers/002/" + f for f in ("Statement.lean", "proof-map.tex", "proof-map.pdf")}:
        require(prior[p] == base[p] == head[p], p)
    editorial = {FOLDER + f for f in ("CITATION.cff", "PUBLICATION.md", "README.md",
                                      "paper/paper.tex", "paper/paper.pdf")}
    for files in (prior, base):
        changes = {p for p in files.keys() | head.keys() if p.startswith(FOLDER) and files.get(p) != head.get(p)}
        require(changes == editorial and all(head[p].startswith("100644:") for p in changes), changes)
    for p in base.keys() | head.keys():
        if p.endswith(".lean") or p.startswith(("problems/", ".github/")):
            if p not in editorial | {"problems/README.md", ".github/workflows/editorial-002.yml"}:
                require(base.get(p) == head.get(p), p)
    inventory = git("show", "HEAD:" + row["inventory"])
    require(sha256(inventory).hexdigest() == row["inventory_sha256"] and
            len(json.loads(inventory)["claims"]) == row["contracts"] == 42, "Statement inventory")
    statement = re.compile(rb"\\begin\{(abstract|theorem|lemma|corollary)\}.*?\\end\{\1\}", re.S)
    def blocks(rev):
        return [m[0] for m in statement.finditer(file_at(rev, "paper/paper.tex"))]
    require(len(blocks(PRIOR)) == 5 and blocks(PRIOR) == blocks("HEAD"), "Changed abstract or theorem")
    subprocess.run([sys.executable, "-B", TOOLS + "referee_statements.py"], check=True)
    subprocess.run([sys.executable, "-B", "-m", "unittest", "discover", "-s", "tools/tests",
                    "-p", "test_delivery.py"], check=True)
    print("Matched 605 inputs with", frozen, "and", PREDECESSOR, "including all 42 statements.")


def manuscript(row):
    sys.path.insert(0, TOOLS)
    from check_edition import presentation_source, series_source

    require(sha256(file_at("HEAD", "paper/paper.pdf")).hexdigest() == PDF, "Wrong PDF")
    cff = file_at("HEAD", "CITATION.cff").decode()
    require('version: "2.0.4"' in cff.splitlines() and TAG in cff, "Citation version mismatch")
    with tempfile.TemporaryDirectory() as directory:
        work = Path(directory)
        tex = file_at("HEAD", "paper/paper.tex").decode()
        (work / "paper.tex").write_bytes(tex.encode())
        series_source(tex, "002", row["version"], TAG, work)
        presentation_source(tex, work)
        # The manuscript contains its own bibliography.
        for _ in range(3):
            run = subprocess.run(["pdflatex", "-no-shell-escape", "-halt-on-error",
                                  "-interaction=nonstopmode", "paper.tex"], cwd=work,
                                 stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
            require(run.returncode == 0, run.stdout[-2500:].decode(errors="replace"))
        log = (work / "paper.log").read_text(errors="replace")
        issues = re.findall(r"(?im)^.*(?:overfull \\[hv]box|missing character|undefined references|"
                            r"(?:Citation|Reference) .* undefined|labels may have changed).*$", log)
        require(not issues and (work / "paper.pdf").stat().st_size > 0, str(issues))
    print("Rebuilt", TAG, "with pdfLaTeX. The checksum identifies the published PDF.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("stage", choices=["proof", "manuscript"])
    args = parser.parse_args()
    sha = git("rev-parse", "HEAD").decode().strip()
    require(sha == os.environ.get("GITHUB_SHA", sha), "Wrong checkout")
    {"proof": proof, "manuscript": manuscript}[args.stage](edition())
