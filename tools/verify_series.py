"""Compare the December editorial series with prior proof sources and re-typeset the papers."""

import argparse
from functools import cache
from hashlib import sha256
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile


BASE = "7b5068bec7ee6c83765f731bb6225fe8e8d3b413"
TOOLS = "tools/skills/project-lemma-publication/scripts/"
UPSTREAM = "problems/001-mills-number-14/formal/"
LAKE_USERS = {"003", "004", "006", "007", "008", "009", "010"}
LAKE_PINS = tuple(UPSTREAM + name for name in ("lakefile.toml", "lake-manifest.json", "lean-toolchain"))
# Historical links, revisions and inventory hashes in paper-number order.
FIELDS = "folder predecessor proof_revision primary_url proof_url contracts inventory_sha256 inventory".split()
HISTORY = "832c2636c2998b4064f13c4d4130723e5e1c3e333afc9ad8d862d4af8a9dd542"
OBJECTS = "0329f16ba81aaac37420b74f7c61efdd727dfc5e1cf2c18e7013f3f27cf2c655"


def require(ok, message):
    if not ok:
        raise ValueError(message)


def fingerprint(value):
    return sha256(json.dumps(value, sort_keys=True, separators=(",", ":")).encode()).hexdigest()


def git(*args):
    return subprocess.check_output(["git", "--no-replace-objects", *args])


@cache
def tree(revision):
    files = {}
    for record in git("ls-tree", "-rz", revision).decode().split("\0"):
        if record:
            entry, path = record.split("\t", 1)
            mode, _, oid = entry.split()
            files[path] = mode + ":" + oid
    return files


def selected(files, number, paper):
    """Include local evidence, workflow and shared inputs used at the cited revision."""
    workflow = paper["predecessor"].rsplit("-v", 1)[0] + ".yml"
    exact = {".github/workflows/" + workflow, TOOLS + "formal_gate.py"}
    roots = [paper["folder"] + "/"]
    if number == "002":
        roots.extend([UPSTREAM, ".github/actions/problem002-lean/"])
    else:
        exact.update(TOOLS + f + ".py" for f in ("referee", "referee_replay", "referee_statements"))
        exact.add("tools/tests/test_referee.py")
    if number in LAKE_USERS:
        exact.update(LAKE_PINS)
    if number in ("020", "021"):
        exact.update((".gitattributes", "tools/package_release.py", TOOLS + "audit_release.py"))
    for path in files:
        if not path.startswith(tuple(roots)):
            continue
        editorial = ("/publication-actions/" in path or "/paper/" in path
                     or path.endswith((".md", ".cff", "/hosted-exact-source-receipt.json")))
        if not editorial or path.endswith(".lean"):
            exact.add(path)
    return {path: files[path] for path in exact}


def pins(series):
    """Check just the shared Lake files on later commits, without claiming a series replay."""
    current = tree("HEAD")
    for number, _, paper in series:
        if number in LAKE_USERS:
            revision = paper["proof_revision"]
            prior = tree(revision)
            for path in LAKE_PINS:
                require(path in prior and current.get(path) == prior[path],
                        f"{number} differs from {revision} at {path}")
            print(number, revision, "matches all three shared Lake inputs")


def proof(series):
    base, current = tree(BASE), tree("HEAD")
    mutable = re.compile(r"problems/\d{3}-[^/]+/(?:README\.md|PUBLICATION\.md|CITATION\.cff|"
                         r"paper/(?:[^/]+\.(?:tex|bib)|paper\.(?:pdf|bbl)))")
    for path in base.keys() | current.keys():
        if not path.startswith("problems/") or base.get(path) == current.get(path):
            continue
        require(path == "problems/README.md" or mutable.fullmatch(path), f"Unexpected change {path}")
        require(path not in current or current[path].startswith("100644:"), f"Unexpected mode {path}")

    inputs, total = {}, 0
    for number, _, paper in series:
        revision = paper["proof_revision"]
        prior = selected(tree(revision), number, paper)
        actual = selected(current, number, paper)
        for path in prior.keys() | actual.keys():
            require(prior.get(path) == actual.get(path), f"{number} differs from {revision} at {path}")
        inputs.update(actual)
        raw = git("show", "HEAD:" + paper["inventory"])
        require(sha256(raw).hexdigest() == paper["inventory_sha256"], f"{number} inventory changed")
        count = len(json.loads(raw)["claims"])
        require(count == paper["contracts"], f"{number} contract count changed")
        total += count
        print(number, revision, len(actual), "paths,", count, "contracts", paper["primary_url"])
    require(total == 391 and len(inputs) == 1866 and fingerprint(inputs) == OBJECTS, "Coverage changed")
    subprocess.run([sys.executable, "-B", TOOLS + "referee_statements.py"], check=True)
    # Only the source tests apply here. Keep the optional Lean test disabled even on a developer machine.
    env = dict(os.environ, PATH="", PROJECT_LEMMA_TEST_LEAN="")
    subprocess.run([sys.executable, "-B", "tools/tests/test_referee.py", "-v"], env=env, check=True)
    print("Compared 1,866 proof inputs and 391 statements. No Lean replay.")


def manuscripts(series):
    for number, tag, paper in series:
        root = paper["folder"] + "/"
        version = paper["version"]
        cff = git("show", "HEAD:" + root + "CITATION.cff").decode()
        versions = [line.split(":", 1)[1].strip().strip("'\"") for line in cff.splitlines()
                    if line.lstrip().startswith("version:")]
        require(versions and set(versions) == {version}, f"{tag} CFF version")
        pdf = git("show", "HEAD:" + root + "paper/paper.pdf")
        require(pdf.startswith(b"%PDF-") and sha256(pdf).hexdigest() == paper["pdf_sha256"], f"{tag} PDF")
        with tempfile.TemporaryDirectory() as temp:
            work = Path(temp)
            for path in tree("HEAD"):
                if path.startswith(root + "paper/") and path.endswith((".tex", ".bib")):
                    (work / Path(path).name).write_bytes(git("show", "HEAD:" + path))
            tex = (work / "paper.tex").read_text(encoding="utf-8")
            require(re.findall(r"(?m)^\\newcommand\{\\PLversion\}\{([^}]+)\}", tex) == [version],
                    f"{tag} TeX version")
            print("Rebuilding", tag, flush=True)
            latex = ["pdflatex", "-no-shell-escape", "-halt-on-error", "-interaction=nonstopmode", "paper"]
            for run in range(3):
                if run == 1 and b"\\bibdata{" in (work / "paper.aux").read_bytes():
                    subprocess.run(["bibtex", "paper"], cwd=work, check=True)
                subprocess.run(latex, cwd=work, check=True)
            log = (work / "paper.log").read_text(errors="replace")
            require(not re.search(r"undefined (?:references|citations)|(?:Citation|Reference) .* undefined",
                                  log, re.I), f"{tag} unresolved references")
            require((work / "paper.pdf").stat().st_size > 0, f"{tag} empty rebuild")
    print("Rebuilt all 22 manuscripts. PDF checksums refer to committed files.")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("stage", choices=["proof", "manuscripts", "pins"],
                        help="Use pins on later commits, proof or manuscripts at an edition tag")
    args = parser.parse_args()
    head = git("rev-parse", "HEAD").decode().strip()
    require(head == os.environ.get("GITHUB_SHA", head), "Wrong checkout")
    print("Series commit", head, flush=True)
    data = json.loads(git("show", "HEAD:editions/series.json"))
    # The aggregate fingerprints describe the 22 original editorial tags only.
    # A later edition is verified separately against its own tag by paper_pages.
    if args.stage == "pins":
        original = json.loads(git("show", "a4bafbd3919ef320c57fd082b71a549883fea74f:editions/series.json"))
        require(all(data.get(k) == v for k, v in original.items()), "Historical series changed")
        data = original
    series = sorted((str(p["number"]).zfill(3), tag, p) for tag, p in data.items())
    history = [[n, *(p[key] for key in FIELDS)] for n, _, p in series]
    require(fingerprint(history) == HISTORY, "Unexpected predecessor, evidence or inventory")
    for _, tag, p in series:
        require(tag == p["predecessor"].rsplit("-v", 1)[0] + "-v" + p["version"], f"Wrong tag {tag}")
    {"proof": proof, "manuscripts": manuscripts, "pins": pins}[args.stage](series)


if __name__ == "__main__":
    main()
