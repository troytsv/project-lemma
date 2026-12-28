"""Compare the positions editions with issued manuscripts and original proofs.

Stage the reviewed files, checker and workflow. From the repository root run
python3 -I -B tools/verify_review.py digest, review the list and set REVIEWED
to the printed digest. Restage the checker. Only that field is masked.
The digest binds reader decisions to the files. It cannot judge mathematical meaning.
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
from verify_series import TOOLS, fingerprint, git, require, selected, tree

sys.path.insert(0, str(Path(TOOLS).resolve()))
from referee_statements import check_statement
import check_edition as edition


BASE = "b5d921fce2d0663e2edab2fc88acece71be36daa"
REVIEWED = "fdbe84f9afab71fde2dbb19ed27f1892dfb9c0aa5cfd27e444fb6692f8e086e4"
PAPERS = ("005", "011", "014")
ISSUED = "4335551267d61f05e3c73b91538c36c67274ab4f"
PREVIOUS = {"005": "interval-semigroup-chomp-v1.0.5", "011": "two-row-latin-imbalance-v3.0.5",
            "014": "dihedral-difference-bases-242-v1.0.5"}
PREVIOUS_PDF = {"005": "5af27cd11e95abbaef0895b40f28459b624020eb558efbf8c986d0cc142406ba",
                "011": "2a5f607f8c4653cd94a154066f92d965d1235d433cb3e01df305b493236d3201",
                "014": "975d713b1e958bc304569b8b8b6177c0878b455fee2cb098f5bdc71f411dc596"}
RELEASE_DATE = "28 December 2026"
GATE = "tools/verify_review.py"
WORKFLOW = ".github/workflows/review-editions.yml"
SERIES = "editions/series.json"
BIB = {"005": {"paper/references.bib", "paper/paper.bbl"},
       "011": {"paper/references.bib"}, "014": {"paper/references.bib"}}
EDITABLE = {"CITATION.cff", "README.md", "PUBLICATION.md", "paper/paper.tex", "paper/paper.pdf"}
CLAIMS = re.compile(r"\\begin\{(theorem|lemma|corollary|proposition|definition|example)\}(.*?)\\end\{\1\}", re.S)


def editable(number):
    return EDITABLE | BIB[number] | ({"GUIDE.md"} if number == "005" else set())


def unique(pairs):
    require(len(dict(pairs)) == len(pairs), "Duplicate JSON key")
    return dict(pairs)


def read(rev, name):
    return json.loads(git("show", rev + ":" + name), object_pairs_hook=unique)


def delta(staged):
    require(re.fullmatch("[0-9a-f]{40}", BASE), "Supply the full reviewed base commit")
    args = ["diff", "--no-renames", "--raw", "--no-abbrev", "-z", BASE]
    parts = git(*args, "--cached" if staged else "HEAD").split(b"\0")
    require(parts.pop() == b"" and len(parts) % 2 == 0, "Incomplete raw diff")
    changes = {}
    for raw, name in zip(parts[::2], parts[1::2], strict=True):
        _, mode, _, oid, status = raw.decode().split()
        require(mode == "100644" and status in ("A", "M"), f"Unexpected mode or removal: {name}")
        changes[name.decode()] = oid
    require(GATE in changes and WORKFLOW in changes, "Include the checker and named workflow")
    source = git("show", (":" if staged else "HEAD:") + GATE)
    masked, count = re.subn(rb'(?m)^REVIEWED = "(?:UNACCEPTED_DRAFT|[0-9a-f]{64})"$',
                            b'REVIEWED = "UNACCEPTED_DRAFT"', source)
    require(count == 1, "Expected one review digest field")
    changes[GATE] = sha256(masked).hexdigest()
    return changes


def editions(changes):
    old, new = read(BASE, SERIES), read("HEAD", SERIES)
    catalogue = read(BASE, "docs/catalogue.json")["papers"]
    allowed = {GATE, WORKFLOW, SERIES, "README.md", "problems/README.md", "editions/README.md"}
    require(PAPERS == tuple(PREVIOUS), "Wrong paper selection")
    for number in PAPERS:
        info = catalogue[number]
        prior, commit = info["tag"], info["release_commit"]
        require((prior, commit) == (PREVIOUS[number], ISSUED), f"Wrong predecessor for {number}")
        require(git("rev-parse", f"refs/tags/{prior}^{{commit}}").decode().strip() == commit,
                f"{prior} moved")
        row = old[prior]
        require(row == read(commit, SERIES)[prior] and row["number"] == number
                and (row["title"], row["version"], row["pdf_sha256"], row["proof_revision"],
                     row["proof_url"], row["primary_url"]) ==
                    tuple(info[k] for k in ("title", "version", "pdf_sha256", "proof_revision",
                                            "proof", "verification")), f"Check {prior} against its receipt")
        stem, patch = prior.rsplit(".", 1)
        tag = stem + "." + str(int(patch) + 1)
        require(tag not in old and tag in new, f"Expected a new row for {tag}")
        folder = row["folder"] + "/"
        allowed.update(folder + path for path in editable(number))
        require(row["pdf_sha256"] == PREVIOUS_PDF[number] ==
                sha256(git("show", commit + ":" + folder + "paper/paper.pdf")).hexdigest(),
                f"Wrong reviewed predecessor PDF for {tag}")
        files, issued = tree("HEAD"), tree(commit)
        bibliography = BIB[number]
        expected = bibliography | {"paper/paper.pdf", "paper/paper.tex"}
        require({p[len(folder):] for p in files if p.startswith(folder + "paper/")} == expected
                and all(files[folder + p].startswith("100644:") for p in expected),
                f"Unexpected manuscript files or modes for {tag}")
        require(all(files[folder + p] == issued[folder + p] for p in bibliography),
                f"Bibliography differs from {prior}")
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


def move_caption(tex):
    caption = r"\datatitle{tab:span}{Necessary lengths at order \(242\) for a putative basis of size \(23\).}"
    anchor = "progression satisfy the following bounds.\n"
    require(tex.count(caption) == tex.count(anchor) == 1 and anchor + r"\[" in tex
            and "\\end{theorem}\n\n" + caption + "\n\n" in tex, "014 issued caption")
    return tex.replace(caption + "\n\n", "").replace(anchor, anchor + caption + "\n")


def sources(number, tag, file, issued):
    prior = file("paper/paper.tex", issued).decode()
    current = file("paper/paper.tex").decode()
    if number == "014":
        prior = move_caption(prior)
        require(current.count(r"\datatitle{tab:span}") == 1, "014 Table 1 anchor")
    preamble = prior.partition(r"\begin{document}")[0]
    preamble = preamble.replace(PREVIOUS[number], tag).replace("19 December 2026", RELEASE_DATE)
    version_marker = r"\newcommand{\PLversion}{"
    preamble = preamble.replace(version_marker + PREVIOUS[number].rsplit("-v", 1)[1],
                                version_marker + tag.rsplit("-v", 1)[1])
    if number == "014":
        # The caption now introduces an array inside the theorem.
        preamble = preamble.replace(
            r"\newcommand{\datatitle}",
            r"\AddToHook{env/theorem/begin}{\relpenalty=10000 \emergencystretch=1.5em}" + "\n"
            + r"\newcommand{\datatitle}")
        preamble = preamble.replace(
            r"\textbf{Table~\thetable.} #2\par}\smallskip}",
            r"\textbf{Table~\thetable.} #2\par}\nobreak" + "\n"
            + r"  \AddToHookNext{env/array/begin}{\normalfont}}")
    require(current.partition(r"\begin{document}")[0] == preamble, f"{tag} manuscript preamble")
    require(PREVIOUS[number] not in current and tag in current, f"{tag} release references")
    commands = [r"\bibliographystyle{plain}", r"\bibliography{references}"]
    claims = CLAIMS.findall(prior)
    require([kind for kind, _ in claims] == ["theorem"] * (3 if number == "014" else 1),
            f"{tag} prior theorems")

    def parts(tex):
        active = re.sub(r"(?<!\\)%[^\n]*", "", tex)
        body = edition.manuscript_body(tex)
        require(FILE_COMMAND.findall(active) == commands and IMPORTS.findall(active) == IMPORTS.findall(prior),
                f"Unexpected TeX input in {tag}")
        require(active.count(r"\begin{document}") == active.count(r"\end{document}") == 1
                and CLAIMS.findall(tex) == CLAIMS.findall(body) == claims
                and len(BOUNDARY.findall(active)) == 2 * len(claims), f"Review changed statements in {tag}")
        if number == "005":
            # The theorem refers to the whole table, including the Bob windows.
            table, = re.findall(r"\\begin\{table\}(.*?)\\end\{table\}", body, re.S)
            require(body.count(r"\label{tab:outcomes}") == 1 and r"\label{tab:outcomes}" in table,
                    f"{tag} outcomes reference")
            rows, = re.findall(r"\\begin\{tabular\}(.*?)\\end\{tabular\}", table, re.S)
            return rows
        if number == "011":
            displays = re.findall(r"\\\[(.*?)\\\]", body, re.S)
            objective, = [s for s in displays if r"D_{uv}=" in s]
            interval, = [s for s in displays if r"\frac{256}{2187}" in s]
            # Only the final period moved outside the box.
            end = r"\ldots .}" if tex == prior else r"\ldots}\,."
            require(interval.endswith(end + "\n"), f"{tag} boxed interval punctuation")
            return objective, interval.removesuffix(end + "\n")

    require(parts(prior) == parts(current), f"{tag} table or bound changed")
    return current, claims


def records(number, tag, row, issued, file, date):
    require(date == RELEASE_DATE, f"{tag} release date")
    day = datetime.strptime(date, "%d %B %Y").date()
    version, prior = row["version"], row["predecessor"]
    cff = file("CITATION.cff", issued).decode().replace(prior, tag)
    cff = cff.replace('version: "' + prior.rsplit("-v", 1)[1] + '"', f'version: "{version}"')
    cff = re.sub(r'(?m)^date-released: "[\d-]+"$', f'date-released: "{day}"', cff)
    cff = re.sub(r"(?m)^  year: \d{4}$", f"  year: {day.year}", cff)
    url = edition.release_url(tag, version)
    readme = file("README.md").decode()
    own = re.findall(re.escape(edition.RELEASES + prior.rsplit("-v", 1)[0]) + r"-v[^)\s]+", readme)
    prefix = edition.RELEASES + prior.rsplit("-v", 1)[0]
    # 011 cites the earlier bounds before giving its own release.
    expected_links = [prefix + "-v2.0.0", prefix + "-v1.0.0", url] if number == "011" else []
    require(own == expected_links, f"{tag} README release links")
    if number == "014":
        require(r"along any sequence of such bases with $p\to\infty$" in readme
                and "any unbounded sequence of such bases" not in readme, "014 limit condition")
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


def check_bbl(number, tag, file, issued, tex, generated):
    if "paper/paper.bbl" in BIB[number]:
        require(generated == file("paper/paper.bbl", issued), f"{tag} regenerated bibliography")
    else:
        citations = re.findall(r"\\cite(?:\[[^\]]*\])?\{([^{}]+)\}", edition.manuscript_body(tex))
        keys = {key.strip() for group in citations for key in group.split(",")}
        items = re.findall(r"\\bibitem\{([^{}]+)\}", generated.decode())
        require(generated.count(br"\begin{thebibliography}") == 1
                and generated.rstrip().endswith(br"\end{thebibliography}")
                and keys and sorted(keys) == sorted(items), f"{tag} generated bibliography entries")


def manuscript(number, tag, row, issued):
    folder = row["folder"] + "/"
    version = row["version"]

    def file(name, rev="HEAD"):
        return git("show", rev + ":" + folder + name)

    tex, claims = sources(number, tag, file, issued)
    date, = re.findall(r"(?m)^\\date\{(.+?)\}$", tex)
    url = records(number, tag, row, issued, file, date)
    with TemporaryDirectory() as tmp:
        work = Path(tmp).resolve()
        (work / "paper.tex").write_bytes(tex.encode())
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
        expected = {work / "paper.tex"}
        bbl = work / "paper.bbl"
        for command in (latex, ["bibtex", "paper"], latex, latex, latex):
            env = dict(os.environ, max_print_line="79") if command[0] == "bibtex" else os.environ
            run = subprocess.run(command, cwd=work, env=env, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
            require(not run.returncode, f"{tag} {run.stdout[-2000:].decode(errors='replace')}")
            if command[0] == "bibtex":
                check_bbl(number, tag, file, issued, tex, bbl.read_bytes())
                expected.add(bbl)
            else:
                check_recorder(work, expected, tag)
        logs = "\n".join((work / name).read_text(errors="replace") for name in ("paper.log", "paper.blg"))
        errors = re.findall(r"(?im)^.*(?:overfull \\[hv]box|undefined (?:references|citations)|missing character|"
                            r"(?:Citation|Reference) .* undefined|Warning--|labels may have changed).*$", logs)
        rebuilt = (work / "paper.pdf").read_bytes()
        require(not errors and url in edition.pdf_uris(rebuilt), f"{tag} rebuild or release link: {errors}")
        print(tag, row["pdf_sha256"], "committed PDF checked, sources rebuilt separately")


def main():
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
        require(os.environ.get("GITHUB_REF", "refs/heads/release/review-positions-final-20261228") ==
                "refs/heads/release/review-positions-final-20261228", "Wrong release branch")
        require(git("merge-base", BASE, head).decode().strip() == BASE, "Wrong base")
        require(digest == REVIEWED, f"Review changed files at {head} before accepting {digest}")
        for entry in list(editions(changes)):
            (proof if stage == "proof" else manuscript)(*entry)
        print(f"PASS {stage} at {head}. No Lean replay.")


if __name__ == "__main__":
    main()
