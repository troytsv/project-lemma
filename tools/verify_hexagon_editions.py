"""Check the two citation and attribution corrections against the preceding releases."""
import argparse
from hashlib import sha256
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile

from verify_series import TOOLS, git, require, selected, tree

BASE = "c880d4ce7598984f3b774e41904c341d07ae4374"
EDITIONS = {
    "mills-14-v1.0.5": ("mills-14-v1.0.4", "4335551267d61f05e3c73b91538c36c67274ab4f", 53, 7),
    "cover-40-12-2-v2.0.5": ("cover-40-12-2-v2.0.4", "d174b19f22ee584148ed1fa4a44a90c27811c595", 605, 14),
}


def proof(tag, row):
    prior, commit, count, pages = EDITIONS[tag]
    require(git("rev-parse", "refs/tags/" + prior + "^{commit}").decode().strip() == commit, prior)
    old = json.loads(git("show", BASE + ":editions/series.json"))[prior]
    require(row == dict(old, predecessor=prior, version=tag.split("-v")[-1],
                        pages=pages, pdf_sha256=row["pdf_sha256"]), tag)
    n = row["number"]
    inputs = selected(tree(row["proof_revision"]), n, row)
    require(len(inputs) == count, "Unexpected proof scope")
    for rev in (commit, BASE, "HEAD"):
        require(selected(tree(rev), n, row) == inputs, "Proof inputs differ at " + rev)
    inventory = git("show", "HEAD:" + row["inventory"])
    require(sha256(inventory).hexdigest() == row["inventory_sha256"] and
            len(json.loads(inventory)["claims"]) == row["contracts"], "Changed inventory")
    pattern = re.compile(rb"\\begin\{(abstract|theorem|lemma|corollary|proposition|definition)\}.*?\\end\{\1\}", re.S)

    def blocks(ref):
        tex = git("show", ref + ":" + row["folder"] + "/paper/paper.tex")
        return [match[0] for match in pattern.finditer(tex)]

    require(blocks(commit) and blocks(commit) == blocks("HEAD"), "Changed mathematical statements")
    print(tag, count, "proof inputs match", row["proof_revision"], row["contracts"], "contracts")


def rebuild(tag, row):
    sys.path.insert(0, TOOLS)
    from check_edition import presentation_source, series_source

    folder = row["folder"] + "/"
    pdf = git("show", "HEAD:" + folder + "paper/paper.pdf")
    require(sha256(pdf).hexdigest() == row["pdf_sha256"], tag)
    citation = git("show", "HEAD:" + folder + "CITATION.cff").decode()
    require(tag in citation and f'version: "{row["version"]}"' in citation, "Wrong citation")
    with tempfile.TemporaryDirectory() as temp:
        work = Path(temp)
        for path in tree("HEAD"):
            if path.startswith(folder + "paper/") and path.endswith((".tex", ".bib")):
                (work / Path(path).name).write_bytes(git("show", "HEAD:" + path))
        tex = (work / "paper.tex").read_text(encoding="utf-8")
        series_source(tex, row["number"], row["version"], tag, work)
        presentation_source(tex, work)
        latex = ["pdflatex", "-no-shell-escape", "-halt-on-error", "-interaction=nonstopmode", "paper"]
        commands = [latex]
        if (work / "references.bib").exists():
            commands.append(["bibtex", "paper"])
        for command in commands + [latex] * 3:
            result = subprocess.run(command, cwd=work, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
            require(result.returncode == 0, result.stdout[-2000:].decode(errors="replace"))
        log = (work / "paper.log").read_text(errors="replace")
        errors = re.findall(r"(?im)^.*(?:overfull \\[hv]box|missing character|undefined references|"
                            r"(?:Citation|Reference) .* undefined|labels may have changed).*$", log)
        require(not errors and (work / "paper.pdf").stat().st_size > 0, errors)
        print("Rebuilt", tag)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("stage", choices=("proof", "manuscripts"))
    stage = parser.parse_args().stage
    head = git("rev-parse", "HEAD").decode().strip()
    require(head == os.environ.get("GITHUB_SHA", head), "Unexpected commit")
    register = json.loads(git("show", "HEAD:editions/series.json"))
    for name in EDITIONS:
        (proof if stage == "proof" else rebuild)(name, register[name])
    if stage == "proof":
        subprocess.run([sys.executable, "-B", TOOLS + "referee_statements.py"], check=True)
