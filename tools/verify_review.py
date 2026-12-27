"""Check a reviewed batch of patch editions against the issued papers and proof commits.

From the repository root, stage the reviewed files, run this script with digest and
put the printed SHA-256 in BATCH. Commit the gate and the reviewed files together.
The digest fixes the text a reader reviewed. It cannot decide mathematical equivalence.
"""

import argparse
from datetime import datetime
from hashlib import sha256
import json
import os
from pathlib import Path
import re
import subprocess
import sys
from tempfile import TemporaryDirectory

sys.path.insert(0, str(Path(__file__).resolve().parent))
from verify_series import LAKE_PINS, LAKE_USERS, TOOLS, fingerprint, git, require, selected, tree

sys.path.insert(0, str(Path(TOOLS).resolve()))
from referee_statements import check_statement
import check_edition as edition


BATCH = ("824641871c1c5a638797ebffd803322a22ce9694", ("008", "015", "016"),
         "d6a5673c475ddf9bf142d1d4798e35cbdd4852ec63472f9cf72c4ef136a70656")
BASE, PAPERS, REVIEWED = BATCH
GATE = "tools/verify_review.py"
WORKFLOW = ".github/workflows/review-editions.yml"
SERIES = "editions/series.json"
EDITABLE = {"CITATION.cff", "README.md", "PUBLICATION.md", "CHANGELOG.md", "GUIDE.md",
            "paper/paper.tex", "paper/paper.pdf", "paper/references.bib"}
CLAIMS = re.compile(r"\\begin\{(theorem|lemma|corollary|proposition|definition)\}(.*?)\\end\{\1\}", re.S)


def unique(pairs):
    require(len(dict(pairs)) == len(pairs), "Duplicate JSON key")
    return dict(pairs)


def read(rev, name):
    return json.loads(git("show", rev + ":" + name), object_pairs_hook=unique)


def delta(staged):
    args = ["diff", "--no-renames", "--raw", "--no-abbrev", "-z", BASE]
    parts = git(*args, "--cached" if staged else "HEAD").split(b"\0")[:-1]
    changes = {}
    for raw, name in zip(parts[::2], parts[1::2], strict=True):
        _, mode, _, oid, status = raw.decode().split()
        require(mode == "100644" and status in ("A", "M"), f"Unexpected mode or removal: {name}")
        changes[name.decode()] = oid
    require(GATE in changes and WORKFLOW in changes, "Include the checker and named workflow")
    del changes[GATE]  # The checker contains this digest.
    return changes


def editions(changes):
    old, new = read(BASE, SERIES), read("HEAD", SERIES)
    catalogue = read(BASE, "docs/catalogue.json")["papers"]
    allowed = {WORKFLOW, SERIES, "README.md", "problems/README.md", "editions/README.md"}
    require(PAPERS and len(set(PAPERS)) == len(PAPERS), "Empty or repeated paper selection")
    for number in PAPERS:
        info = catalogue[number]
        prior, commit = info["tag"], info["release_commit"]
        require(git("rev-parse", f"refs/tags/{prior}^{{commit}}").decode().strip() == commit,
                f"{prior} moved")
        row = old[prior]
        require(row == read(commit, SERIES)[prior] and row["number"] == number and number != "002"
                and (row["title"], row["version"], row["pdf_sha256"], row["proof_revision"],
                     row["proof_url"], row["primary_url"]) ==
                    tuple(info[k] for k in ("title", "version", "pdf_sha256", "proof_revision",
                                            "proof", "verification")), f"Check {prior} against its receipt")
        stem, patch = prior.rsplit(".", 1)
        tag = stem + "." + str(int(patch) + 1)
        require(tag not in old and tag in new, f"Expected a new row for {tag}")
        folder = row["folder"] + "/"
        allowed.update(folder + path for path in EDITABLE)
        pdf = sha256(git("show", "HEAD:" + folder + "paper/paper.pdf")).hexdigest()
        require(pdf != row["pdf_sha256"] and type(new[tag]["pages"]) is int
                and new[tag]["pages"] > 0, f"Check the new PDF for {tag}")
        old[tag] = dict(row, predecessor=prior, version=tag.rsplit("-v", 1)[1],
                        pdf_sha256=pdf, pages=new[tag]["pages"])
        yield number, tag, old[tag], commit
    require(fingerprint(new) == fingerprint(old), "Series history, scope or proof reference changed")
    require(not changes.keys() - allowed, f"Unexpected edits: {sorted(changes.keys() - allowed)}")


def proof(number, tag, row, issued):
    folder = row["folder"] + "/"
    proof_sha = row["proof_revision"]
    workflow = ".github/workflows/" + tag.rsplit("-v", 1)[0] + ".yml"

    def inputs(rev):
        files = tree(rev)
        chosen = selected(files, number, row)
        # Include numerical Markdown, certificates and every other non-editorial file.
        chosen.update((k, v) for k, v in files.items()
                      if k.startswith(folder) and k[len(folder):] not in EDITABLE)
        return chosen

    original, previous = inputs(proof_sha), inputs(issued)
    require(previous == inputs(BASE) == inputs("HEAD"), f"Proof input drift since {row['predecessor']}")
    if original[workflow] != previous[workflow]:
        # The old push filter was extended to watch the three shared Lake inputs.
        before = git("show", proof_sha + ":" + workflow).decode()
        suffix = f"'{workflow}']"
        extra = "".join(f"'{p}', " for p in LAKE_PINS)
        require(number in LAKE_USERS and before.count(suffix) == 1 and
                before.replace(suffix, extra + suffix).encode() == git("show", issued + ":" + workflow),
                f"Unexpected change to {workflow}")
        original[workflow] = previous[workflow]
    require(original == previous, f"Different proof inputs at {proof_sha} for {tag}")
    raw = git("show", "HEAD:" + row["inventory"])
    require(sha256(raw).hexdigest() == row["inventory_sha256"], f"{tag} inventory digest")
    problem = Path(row["folder"])
    _, _, claims = check_statement(problem)
    require(claims == json.loads(raw, object_pairs_hook=unique)["claims"]
            and len(claims) == row["contracts"], f"{tag} statement list")
    print(tag, proof_sha, len(claims), "earlier statements", row["primary_url"])


def manuscript(number, tag, row, issued):
    folder = row["folder"] + "/"
    version = row["version"]

    def file(name, rev="HEAD"):
        return git("show", rev + ":" + folder + name)

    tex = file("paper/paper.tex").decode()
    prior = file("paper/paper.tex", issued).decode()
    require(CLAIMS.findall(prior) and CLAIMS.findall(tex) == CLAIMS.findall(prior),
            f"Review changed statements in {tag}")
    with TemporaryDirectory() as tmp:
        work = Path(tmp)
        for name in ("paper.tex", "references.bib"):
            (work / name).write_bytes(file("paper/" + name))
        header = edition.series_source(tex, number, version, tag, work)
        edition.presentation_source(tex, work)
        date, = re.findall(r"(?m)^\\date\{(.+?)\}$", tex)
        day = datetime.strptime(date, "%d %B %Y").date()
        cff = file("CITATION.cff", issued).decode().replace(row["predecessor"], tag)
        cff = cff.replace('version: "' + row["predecessor"].rsplit("-v", 1)[1] + '"',
                          f'version: "{version}"')
        cff = re.sub(r'(?m)^date-released: "[\d-]+"$', f'date-released: "{day}"', cff)
        cff = re.sub(r"(?m)^  year: \d{4}$", f"  year: {day.year}", cff)
        url = edition.release_url(tag, version)
        require(cff.encode() == file("CITATION.cff") and cff.count(url) == 2
                and f'date-released: "{day}"' in cff, f"{tag} citation mismatch")
        record = file("PUBLICATION.md").decode()
        history = file("PUBLICATION.md", issued).decode().partition("\n\n")[2]
        require(record.startswith(f"# Publication record\n\n## Version {version} · {date}\n")
                and history and record.endswith(history) and tag in record, f"{tag} publication history")
        raw = file("paper/paper.pdf")
        pages, metadata = edition.extract(raw)
        issues = (edition.inspect(pages, metadata, version) + edition.series_pdf(raw, header)
                  + edition.presentation_pdf(pages, url) + edition.compact_pdf(pages, edition.pdf_uris(raw), url))
        require(len(pages) == row["pages"] and metadata["Title"] == row["title"] and not issues,
                f"{tag} PDF title, page count or layout: {issues}")
        latex = ["pdflatex", "-no-shell-escape", "-halt-on-error", "-interaction=nonstopmode", "paper"]
        for command in (latex, ["bibtex", "paper"], latex, latex, latex):
            run = subprocess.run(command, cwd=work, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
            require(not run.returncode, f"{tag} {run.stdout[-2000:].decode(errors='replace')}")
        logs = "\n".join((work / name).read_text(errors="replace") for name in ("paper.log", "paper.blg"))
        errors = re.findall(r"(?im)^.*(?:overfull \\[hv]box|undefined (?:references|citations)|missing character|"
                            r"(?:Citation|Reference) .* undefined|Warning--|labels may have changed).*$", logs)
        rebuilt = (work / "paper.pdf").read_bytes()
        require(not errors and url in edition.pdf_uris(rebuilt), f"{tag} rebuild or release link: {errors}")
        print(tag, row["pdf_sha256"], "committed PDF checked, sources rebuilt separately")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("stage", choices=("digest", "proof", "manuscripts"))
    stage = parser.parse_args().stage
    changes = delta(stage == "digest")
    digest = fingerprint([BASE, PAPERS, changes])
    if stage == "digest":
        print(*sorted(changes), digest, sep="\n")
    else:
        head = git("rev-parse", "HEAD").decode().strip()
        require(head == os.environ.get("GITHUB_SHA", head), "Wrong checkout")
        require(git("merge-base", BASE, head).decode().strip() == BASE, "Wrong base")
        require(digest == REVIEWED, f"Review changed files at {head} before accepting {digest}")
        for entry in list(editions(changes)):
            (proof if stage == "proof" else manuscript)(*entry)
        print(f"PASS {stage} at {head}. No Lean replay.")
