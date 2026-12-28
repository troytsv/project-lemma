"""Check a reviewed batch of patch editions against the issued papers and proof commits.

From the repository root, stage the reviewed files, run this script with digest
and put the printed SHA-256 in BATCH.
Commit the gate and the reviewed files together.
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


BATCH = ("ba3d80cb1da010181c8667faca212a33ddf9ae64", ("013", "018", "024"),
         "5d352b3e43ca7d817e7c318b89f1ae6af0b8b2ecdcbc9a508d28910d5b6231ba")
BASE, PAPERS, REVIEWED = BATCH
ISSUED = "4335551267d61f05e3c73b91538c36c67274ab4f"
PREVIOUS = {"013": "simple-three-design-v6.0.5", "018": "fourteen-block-deficits-v5.0.4",
            "024": "six-row-zebra-paths-v1.0.3"}
RELEASE_DATE = "28 December 2026"
GATE = "tools/verify_review.py"
WORKFLOW = ".github/workflows/review-editions.yml"
SERIES = "editions/series.json"
PARTS = {"013": ("max-overlap.tex", "derived.tex"), "018": (),
         "024": ("jump.tex", "record.tex", "route.tex", "strip.tex", "codes.tex")}
BIB = {"paper/references.bib", "paper/paper.bbl"}
EDITABLE = {"CITATION.cff", "README.md", "PUBLICATION.md", "CHANGELOG.md", "GUIDE.md",
            "paper/paper.tex", "paper/paper.pdf"}
CLAIMS = re.compile(r"\\begin\{(theorem|lemma|corollary|proposition|definition|example)\}(.*?)\\end\{\1\}", re.S)


def editable(number):
    # Only these additional files may differ from the base. The 018 bibliography
    # and 024 code table must be restored verbatim from the issued editions.
    return EDITABLE | {"013": {"paper/" + p for p in PARTS["013"]},
                       "018": BIB,
                       "024": {"paper/codes.tex", "paper/readback.py"}}[number]


def unique(pairs):
    require(len(dict(pairs)) == len(pairs), "Duplicate JSON key")
    return dict(pairs)


def read(rev, name):
    return json.loads(git("show", rev + ":" + name), object_pairs_hook=unique)


def delta(staged):
    require(re.fullmatch("[0-9a-f]{40}", BASE), "Supply the full reviewed base commit")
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
        require((prior, commit) == (PREVIOUS[number], ISSUED), f"Wrong predecessor for {number}")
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
        allowed.update(folder + path for path in editable(number))
        files, issued = tree("HEAD"), tree(commit)
        bibliography = {"paper/references.bib"} if number == "024" else BIB
        expected = bibliography | {"paper/paper.pdf", "paper/paper.tex"} | {"paper/" + p for p in PARTS[number]}
        if number == "024":
            expected.add("paper/readback.py")
        require({p[len(folder):] for p in files if p.startswith(folder + "paper/")} == expected
                and all(files[folder + p].startswith("100644:") for p in expected),
                f"Unexpected manuscript files or modes for {tag}")
        require(all(files[folder + p] == issued[folder + p] for p in bibliography),
                f"Bibliography differs from {prior}")
        if number == "024":
            require(all(files[folder + "paper/" + p] == issued[folder + "paper/" + p]
                        for p in PARTS[number]), f"Restore the five TeX inputs from {prior}")
            path = folder + "paper/readback.py"
            reader = git("show", commit + ":" + path).decode()
            version = tag.rsplit("-v", 1)[1]
            reader = reader.replace(prior, tag).replace("Version 1.0.3", "Version " + version)
            reader = reader.replace("19 December 2026", RELEASE_DATE)
            require(reader.encode() == git("show", "HEAD:" + path), f"{tag} PDF reader changed")
        if number == "018":
            require(files[folder + "GUIDE.md"] == issued[folder + "GUIDE.md"],
                    f"Restore the Table 5 guide from {prior}")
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
    permitted = editable(number)

    def inputs(rev):
        files = tree(rev)
        chosen = selected(files, number, row)
        # Include numerical Markdown, certificates and every other non-editorial file.
        chosen.update((k, v) for k, v in files.items()
                      if k.startswith(folder) and k[len(folder):] not in permitted)
        return chosen

    original, previous = inputs(proof_sha), inputs(issued)
    require(previous == inputs(BASE) == inputs("HEAD"), f"Proof input drift since {row['predecessor']}")
    if number == "018":
        # These two release receipts first appeared after the proof run. They are
        # already compared byte for byte across the issued tag, base and new edition.
        for name in ("intent.json", "outcome.json"):
            path = folder + "publication-actions/v5.0.0.github.release/" + name
            require(path not in original and path in previous, f"Unexpected publication history for {path}")
            original[path] = previous[path]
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


FILE_COMMAND = re.compile(
    r"\\(?:input|@{1,2}input|include|includeonly|includegraphics|import|subfile|verbatiminput|"
    r"lstinputlisting|InputIfFileExists|openin|addbibresource|bibliography(?:style)?)"
    r"(?![a-zA-Z@])(?:\{[^{}]*\})?")
IMPORTS = re.compile(r"\\csname.*?\\endcsname|\\(?:documentclass|usepackage|RequirePackage|IfFileExists)"
                     r"\s*(?:\[[^]]*\]\s*)?\{[^{}]*\}", re.S)
BOUNDARY = re.compile(r"\\(?:begin|end)\s*\{\s*(?:theorem|lemma|corollary|proposition|definition|example)\*?\s*\}")


def relocate_table(prior, current, tag):
    """Apply the one approved 024 display edit to the issued text before comparison."""
    head, start, tail = prior.partition("For smaller widths the values are\n\\[\n")
    array, end, rest = tail.partition("\n\\]\n")
    closing, marker, rest = rest.partition(r"\datatitle{tab:short}")
    caption, _, following = rest.partition("\n")
    require(start and end and marker and array.count("&74 .\n") == 1
            and array.startswith(r"\begin{array}") and array.endswith(r"\end{array}")
            and following.startswith("At width 13"), f"{tag} prior Table 1")
    # Keep both rows and the orientation sentence. The terminal full stop
    # belonged to the old sentence and is now on the sentence citing Table 1.
    table = array.replace("&74 .\n", "&74\n")
    projected = (head + "For smaller widths the values are given in Table~\\ref{tab:short}.\n"
                 + closing + "\\noindent\\begin{minipage}{\\linewidth}\n"
                 + marker + caption + "\n\\centering\n\\(\n" + table
                 + "\n\\)\\par\n\\end{minipage}\\par\\smallskip\n" + following)

    def body(tex):
        _, begin, content = tex.partition(r"\begin{document}")
        content, release, _ = content.partition(r"\def\tagaddress")
        require(begin and release, f"{tag} article boundaries")
        return content

    require(body(projected) == body(current), f"Review changed statements or Table 1 in {tag}")
    return projected


def sources(number, tag, file, issued):
    """Compare statements in each file and in reading order, including all TeX inputs."""
    names = ("paper.tex", *PARTS[number])
    prior = {p: file("paper/" + p, issued).decode() for p in names}
    current = {p: file("paper/" + p).decode() for p in names}
    commands = [r"\input{" + p[:-4] + "}" for p in PARTS[number]]
    commands += [r"\bibliographystyle{plain}", r"\bibliography{references}"]

    def ordered(files):
        for name, text in files.items():
            expected = commands if name == "paper.tex" else []
            active = re.sub(r"(?<!\\)%[^\n]*", "", text)
            require(FILE_COMMAND.findall(active) == expected
                    and IMPORTS.findall(active) == IMPORTS.findall(prior[name]),
                    f"Unexpected TeX input in {tag} {name}")
            claims = CLAIMS.findall(prior[name])
            require((claims or (number == "024" and name != "paper.tex"))
                    and CLAIMS.findall(text) == claims == CLAIMS.findall(active)
                    and len(BOUNDARY.findall(active)) == 2 * len(claims),
                    f"Review changed statements in {tag} {name}")
        body = edition.manuscript_body(files["paper.tex"])
        return CLAIMS.findall(edition.TEX_INPUT.sub(lambda m: files[m[1] + ".tex"], body))

    if number == "024":
        require(len(ordered(prior)) == 3, f"{tag} prior statements")
        prior["paper.tex"] = relocate_table(prior["paper.tex"], current["paper.tex"], tag)
    original = ordered(prior)
    require(len(original) == {"013": 10, "018": 3, "024": 3}[number] and ordered(current) == original,
            f"Review changed statements in {tag}")
    return current, original


ABSTRACT_EDITS = {
    "024": (),
    "013": (("physical incidence counts", "incidence counts"),
            ("seven pentagons in a derived disjointness graph",
             "seven pentagons in the disjointness graph of a balanced derived design whose triples occur once or twice"),
            ("Lean checks the physical statements.",
             "Lean 4 verifies the block restrictions and the existence of a bounded fractional witness.")),
    "018": (("The exact transition from fourteen to fifteen blocks is proved for k at least thirteen "
             "and 13k/4 < v ≤ 10k/3.",
             "For every k ≥ 13, we determine the covering number throughout 13k/4 < v ≤ 10k/3 "
             "and the first order v ≥ k requiring fifteen blocks."),),
}


def records(number, tag, row, issued, file, date):
    require(date == RELEASE_DATE, f"{tag} release date")
    day = datetime.strptime(date, "%d %B %Y").date()
    version, prior = row["version"], row["predecessor"]
    cff = file("CITATION.cff", issued).decode().replace(prior, tag)
    cff = cff.replace('version: "' + prior.rsplit("-v", 1)[1] + '"', f'version: "{version}"')
    cff = re.sub(r'(?m)^date-released: "[\d-]+"$', f'date-released: "{day}"', cff)
    cff = re.sub(r"(?m)^  year: \d{4}$", f"  year: {day.year}", cff)
    for old, new in ABSTRACT_EDITS[number]:
        require(cff.count(old) == 1, f"{tag} prior abstract")
        cff = cff.replace(old, new)
    if number == "013":
        # The issued CFF repeats the paper title on three references. The proof
        # revision gives the correct titles for precisely these three DOI records.
        prefix, marker, refs = cff.partition("\nreferences:\n")
        fixed = file("CITATION.cff", row["proof_revision"]).decode().partition(marker)[2]
        titles = re.compile(r'(?m)^    title: "[^"\n]+"$')
        require(titles.findall(refs) == [f'    title: "{row["title"]}"'] * 3
                and len(titles.findall(fixed)) == 3 and titles.sub("", refs) == titles.sub("", fixed),
                f"{tag} CFF reference structure")
        cff = prefix + marker + fixed
    url = edition.release_url(tag, version)
    readme = file("README.md")
    first_release = readme.decode().partition("](" + edition.RELEASES)[2]
    require(first_release.startswith(tag + ")") or
            (number == "024" and readme == file("README.md", issued)), f"{tag} README release link")
    require(cff.encode() == file("CITATION.cff") and cff.count(url) == 2
            and f'date-released: "{day}"' in cff, f"{tag} citation mismatch")
    record = file("PUBLICATION.md").decode()
    heading, _, history = file("PUBLICATION.md", issued).decode().partition("\n\n")
    start = f"{heading}\n\n## Version {version} · {date}\n\n"
    added = record[len(start):-len(history)]
    archive = url.removesuffix("tag/" + tag) + f"download/{tag}/{tag}"
    links = (archive + ".pdf", archive + "-sources.zip", edition.RELEASES + prior)
    require(record.startswith(start) and history and record.endswith("\n\n" + history)
            and "\n## Version " not in added and all(f"]({link})" in added for link in links),
            f"{tag} publication history")
    return url


def check_recorder(work, expected, tag):
    recorded = (work / "paper.fls").read_text(encoding="utf-8").splitlines()
    used = {(work / line[6:]).resolve() for line in recorded
            if line.startswith("INPUT ") and line.lower().endswith((".tex", ".bbl", ".bib"))}
    require(used == expected, f"{tag} unexpected TeX inputs: {used ^ expected}")


def manuscript(number, tag, row, issued):
    folder = row["folder"] + "/"
    version = row["version"]

    def file(name, rev="HEAD"):
        return git("show", rev + ":" + folder + name)

    texts, claims = sources(number, tag, file, issued)
    tex = texts["paper.tex"]
    date, = re.findall(r"(?m)^\\date\{(.+?)\}$", tex)
    url = records(number, tag, row, issued, file, date)
    with TemporaryDirectory() as tmp:
        work = Path(tmp).resolve()
        for name, text in texts.items():
            (work / name).write_bytes(text.encode())
        (work / "references.bib").write_bytes(file("paper/references.bib"))
        require(CLAIMS.findall(edition.manuscript_body(tex, work)) == claims,
                f"{tag} statement expansion")
        header = edition.series_source(tex, number, version, tag, work)
        edition.presentation_source(tex, work)
        raw = file("paper/paper.pdf")
        pages, metadata = edition.extract(raw)
        issues = (edition.inspect(pages, metadata, version) + edition.series_pdf(raw, header)
                  + edition.presentation_pdf(pages, url) + edition.compact_pdf(pages, edition.pdf_uris(raw), url))
        require(len(pages) == row["pages"] and metadata["Title"] == row["title"] and not issues,
                f"{tag} PDF title, page count or layout: {issues}")
        latex = ["pdflatex", "-recorder", "-no-shell-escape", "-halt-on-error", "-interaction=nonstopmode", "paper"]
        expected = {work / name for name in texts}
        bbl = work / "paper.bbl"
        for command in (latex, ["bibtex", "paper"], latex, latex, latex):
            env = dict(os.environ, max_print_line="79") if command[0] == "bibtex" else os.environ
            run = subprocess.run(command, cwd=work, env=env, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
            require(not run.returncode, f"{tag} {run.stdout[-2000:].decode(errors='replace')}")
            if command[0] == "bibtex":
                if number == "024":  # No BBL issued with this paper.
                    require(bbl.is_file() and b"\\begin{thebibliography}" in bbl.read_bytes(),
                            f"{tag} missing bibliography")
                else:
                    require(bbl.read_bytes() == file("paper/paper.bbl", issued), f"{tag} regenerated bibliography")
                expected.add(bbl)
            else:
                check_recorder(work, expected, tag)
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
