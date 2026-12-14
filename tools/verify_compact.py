"""Compare the 25 compact editions to their published predecessors and rebuild the papers."""

import argparse
from hashlib import sha256
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile

from verify_series import FIELDS, TOOLS, fingerprint, git, require, selected, tree


BASE = "cc6eba38216c106f61eac25843aa88a83a9be964"
# The predecessor names and proof receipts come from the published catalogue at BASE.
# TAGS binds each of the 25 release names to its peeled commit, including 019 v2.0.2.
HISTORY = "80612405469e7ee6ed573429bf7f77fa64bc802011b3b50d67bdbc29e2bf572d"
TAGS = "36f0011db513518ab2e33c77e5990701fb0c1dccfaee7309124787241f34ea49"
PACKAGING = {".gitattributes", "tools/package_release.py", "tools/archive-scope.json",
             TOOLS + "audit_release.py"}


def editions(current):
    old = json.loads(git("show", BASE + ":editions/series.json"))
    require(all(current.get(tag) == row for tag, row in old.items()), "Historical editions changed")
    series = sorted((row["number"], tag, row) for tag, row in current.items() if tag not in old)
    history = [[n, *(row[key] for key in FIELDS)] for n, _, row in series]
    require(fingerprint(history) == HISTORY, "Unexpected predecessor, proof receipt or inventory")
    for n, tag, row in series:
        stem, version = row["predecessor"].rsplit("-v", 1)
        require(tag == stem + "-v" + row["version"] and row["version"] != version, f"{n} wrong tag")
    return series


def proof(series):
    base, current = tree(BASE), tree("HEAD")
    editorial = re.compile(
        r"problems/(?:README\.md|\d{3}-[^/]+/(?:README\.md|PUBLICATION\.md|CITATION\.cff|"
        r"paper/(?:[^/]+\.(?:tex|bib)|paper\.(?:pdf|bbl)))|"
        r"019-six-point-reflections/paper/(?:BUILD\.md|check_paper\.py)|02[456]-[^/]+/paper/readback\.py)")
    for path in base.keys() | current.keys():
        if current.get(path) == base.get(path) or path == ".github/workflows/compact-editions.yml":
            continue
        if (path.startswith(("problems/", ".github/")) or path.endswith(".lean")
                or path in PACKAGING | {"tools/verify_series.py"}):
            require(editorial.fullmatch(path) and current.get(path, "100644:").startswith("100644:"),
                    f"Unexpected change against {BASE} at {path}")

    tags = [row["predecessor"] for _, _, row in series]
    commits = {tag: git("rev-parse", "refs/tags/" + tag + "^{commit}").decode().strip() for tag in tags}
    require(fingerprint(commits) == TAGS, "Published tags moved")
    inputs, total = {}, 0
    for n, _, row in series:
        tag = row["predecessor"]
        previous = tree(commits[tag])
        expected, actual = selected(previous, n, row), selected(current, n, row)
        if n == "002":
            path = "docs/papers/002/Statement.lean"
            expected[path], actual[path] = previous[path], current[path]
        # Workflow triggers and the archive packager evolved after the first series.
        # Freeze them at BASE. The local evidence, Lake pins and referee tools match the tag.
        for path in expected.keys() | actual.keys():
            source = base if path.startswith(".github/workflows/") or path in PACKAGING else previous
            require(actual.get(path) == source.get(path), f"{n} changed input {path}")
        inputs.update(actual)
        raw = git("show", "HEAD:" + row["inventory"])
        require(sha256(raw).hexdigest() == row["inventory_sha256"], f"{n} inventory changed")
        count = len(json.loads(raw)["claims"])
        require(count == row["contracts"], f"{n} statement count changed")
        total += count
        print(n, tag, commits[tag], count, "statements", row["primary_url"])
    inputs.update({path: current[path] for path in PACKAGING})
    require(len(inputs) == 2114 and total == 422, "Coverage changed")
    subprocess.run([sys.executable, "-B", TOOLS + "referee_statements.py"], check=True)
    env = dict(os.environ, PATH="", PROJECT_LEMMA_TEST_LEAN="")
    subprocess.run([sys.executable, "-B", "tools/tests/test_referee.py", "-v"], env=env, check=True)
    print("Compared 2,114 distinct inputs and 422 statements. No Lean replay.")


def manuscripts(series):
    for n, tag, row in series:
        root, version = row["folder"] + "/", row["version"]
        cff = git("show", "HEAD:" + root + "CITATION.cff").decode()
        versions = {line.split(":", 1)[1].strip().strip("'\"") for line in cff.splitlines()
                    if line.lstrip().startswith("version:")}
        require(versions == {version}, f"{tag} CFF version")
        pdf = git("show", "HEAD:" + root + "paper/paper.pdf")
        require(pdf.startswith(b"%PDF-") and sha256(pdf).hexdigest() == row["pdf_sha256"], f"{tag} PDF")
        print("Rebuilding", tag, flush=True)
        with tempfile.TemporaryDirectory() as temp:
            work = Path(temp)
            for path in tree("HEAD"):
                if path.startswith(root + "paper/") and path.endswith((".tex", ".bib")):
                    (work / Path(path).name).write_bytes(git("show", "HEAD:" + path))
            tex = (work / "paper.tex").read_text(encoding="utf-8")
            for name, value in (("PLversion", version), ("PLnumber", n)):
                require(re.findall(r"(?m)^\\newcommand\{\\" + name + r"\}\{([^}]+)\}", tex) == [value],
                        f"{tag} TeX {name}")
            latex = ["pdflatex", "-no-shell-escape", "-halt-on-error", "-interaction=nonstopmode", "paper"]
            for run in range(3):
                if run == 1 and b"\\bibdata{" in (work / "paper.aux").read_bytes():
                    subprocess.run(["bibtex", "paper"], cwd=work, check=True)
                subprocess.run(latex, cwd=work, check=True)
            log = (work / "paper.log").read_text(errors="replace")
            require(not re.search(r"undefined (?:references|citations)|(?:Citation|Reference) .* undefined",
                                  log, re.I), f"{tag} unresolved references")
            require((work / "paper.pdf").stat().st_size > 0, f"{tag} empty rebuild")
    print("Rebuilt all 25 manuscripts. PDF checksums refer to committed files.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("stage", choices=["proof", "manuscripts"])
    args = parser.parse_args()
    head = git("rev-parse", "HEAD").decode().strip()
    require(head == os.environ.get("GITHUB_SHA", head), "Wrong checkout")
    print("Compact edition commit", head, flush=True)
    data = editions(json.loads(git("show", "HEAD:editions/series.json")))
    {"proof": proof, "manuscripts": manuscripts}[args.stage](data)
