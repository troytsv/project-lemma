"""Verify the 24 presentation editions of 19 December 2026 without rerunning Lean."""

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
from verify_series import TOOLS, fingerprint, git, require, selected, tree


BASE = "a4e3949b81aad572f0a27e54bb63f274664d97b5"
STYLE = "a7c26300fd39412d0680d2f9af8941a2a9190a9f"
CHOMP = "89bd6cd43f368e1d7dcba4b6565cf34a12f2d842"
EDITIONS = "5fb60e4e5e5150404a4ab216e266fb830e71adb83acdc48f8f03b694bf783524"


def editions():
    old = json.loads(git("show", BASE + ":editions/series.json"))
    current = json.loads(git("show", "HEAD:editions/series.json"))
    require(all(current.get(tag) == row for tag, row in old.items()), "Historical editions changed")
    new = {tag: row for tag, row in current.items() if tag not in old}
    require(len(new) == 24 and fingerprint(new) == EDITIONS, "Unexpected edition or receipt")
    return sorted((row["number"], tag, row) for tag, row in new.items())


def proof(series):
    base, head = tree(BASE), tree("HEAD")
    allowed = re.compile(
        r"problems/(?:README\.md|(?!002-)\d{3}-[^/]+/(?:README\.md|GUIDE\.md|PUBLICATION\.md|CITATION\.cff|"
        r"paper/(?:[^/]+\.(?:tex|bib)|paper\.(?:pdf|bbl)))|"
        r"019-six-point-reflections/paper/(?:BUILD\.md|build\.py|check_paper\.py)|"
        r"02[456]-[^/]+/paper/readback\.py|026-interval-chomp-counterexample/checks/README\.md)")
    for path in base.keys() | head.keys():
        if base.get(path) == head.get(path) or path == ".github/workflows/presentation-editions.yml":
            continue
        if path.startswith(("problems/", ".github/")) or path.endswith(".lean"):
            require(allowed.fullmatch(path) and head.get(path, "").startswith("100644:"), path)

    shared = PACKAGING | {"docs/papers/002/Statement.lean"}
    for path in shared:
        require(tree(STYLE)[path] == tree(CHOMP)[path] == base[path] == head[path], path)
    inputs, total = set(shared), 0
    for n, _, row in series:
        prior = row["predecessor"]
        commit = CHOMP if n == "026" else STYLE
        require(git("rev-parse", f"refs/tags/{prior}^{{commit}}").decode().strip() == commit,
                f"Predecessor moved: {prior}")
        tagged = selected(tree(commit), n, row)
        require(tagged == selected(base, n, row) == selected(head, n, row), f"{n} changed proof inputs")
        inputs.update(tagged)
        original = selected(tree(row["proof_revision"]), n, row)
        # Some original runs predate the common archive driver and workflow updates.
        # These files must match the published predecessor and BASE, as checked above.
        for path in original.keys() | tagged.keys():
            if path.startswith(".github/workflows/") or path in PACKAGING:
                continue
            require(original.get(path) == tagged.get(path), f"{n} differs from proof run at {path}")
        raw = git("show", "HEAD:" + row["inventory"])
        count = len(json.loads(raw)["claims"])
        require(sha256(raw).hexdigest() == row["inventory_sha256"] and count == row["contracts"],
                f"{n} statement inventory changed")
        total += count
        print(n, prior, count, "statements", row["primary_url"])
    require(len(inputs) == 1539 and total == 380, "Proof coverage changed")
    subprocess.run([sys.executable, "-B", TOOLS + "referee_statements.py"], check=True)
    env = dict(os.environ, PATH="", PROJECT_LEMMA_TEST_LEAN="")
    subprocess.run([sys.executable, "-B", "tools/tests/test_referee.py", "-v"], env=env, check=True)
    print("Matched 1,539 distinct inputs to the prior editions and checked 380 statements. No Lean replay.")


def manuscripts(series):
    sys.path.insert(0, TOOLS)
    from check_edition import presentation_source, series_source

    subprocess.run([sys.executable, "-B", "tools/tests/test_publication_edition.py"], check=True)
    for n, tag, row in series:
        folder = row["folder"] + "/"
        versions = {line.split(":", 1)[1].strip().strip("'\"") for line in
                    git("show", "HEAD:" + folder + "CITATION.cff").decode().splitlines()
                    if line.lstrip().startswith("version:")}
        require(versions == {row["version"]}, f"{tag} citation version mismatch")
        pdf = git("show", "HEAD:" + folder + "paper/paper.pdf")
        require(pdf.startswith(b"%PDF-") and sha256(pdf).hexdigest() == row["pdf_sha256"], tag)
        print("Rebuilding", tag, flush=True)
        with tempfile.TemporaryDirectory() as directory:
            work = Path(directory)
            for path in tree("HEAD"):
                if path.startswith(folder + "paper/") and path.endswith((".tex", ".bib")):
                    (work / Path(path).name).write_bytes(git("show", "HEAD:" + path))
            tex = (work / "paper.tex").read_text(encoding="utf-8")
            series_source(tex, n, row["version"], tag, work)
            presentation_source(tex, work)
            latex = ["pdflatex", "-no-shell-escape", "-halt-on-error", "-interaction=nonstopmode", "paper"]
            for command in (latex, ["bibtex", "paper"], latex, latex, latex):
                run = subprocess.run(command, cwd=work, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
                require(run.returncode == 0, f"{tag} {run.stdout[-2500:].decode(errors='replace')}")
            log = (work / "paper.log").read_text(errors="replace")
            bib = (work / "paper.blg").read_text(errors="replace")
            errors = re.findall(r"(?im)^.*(?:overfull \\[hv]box|undefined references|missing character|"
                                r"(?:Citation|Reference) .* undefined|Warning--|labels may have changed).*$",
                                log + "\n" + bib)
            require(not errors and (work / "paper.pdf").stat().st_size > 0, f"{tag} {errors}")
    print("Rebuilt all 24 manuscripts. Checksums refer to the committed PDFs.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("stage", choices=["proof", "manuscripts"])
    args = parser.parse_args()
    head = git("rev-parse", "HEAD").decode().strip()
    require(head == os.environ.get("GITHUB_SHA", head), "Wrong checkout")
    print("Presentation edition commit", head, flush=True)
    {"proof": proof, "manuscripts": manuscripts}[args.stage](editions())
