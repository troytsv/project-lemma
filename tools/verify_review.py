"""Compare the support editions with the issued papers and the original proof inputs.

Inspect the staged diff before entering any text or script pins. Then run digest
and stage only the printed REVIEWED value. The other fields remain bound.
The digest records a review decision. It cannot assess a mathematical argument.
"""

import argparse
from collections import Counter
from datetime import datetime
import difflib
from hashlib import sha256
import io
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


BASE = "e7177d3ab4df1bba6cc093cd31a4b4fe898e5afe"
REVIEWED = "9da8a3d1465c0418071a2e6d2c66cb2919a61667b59f81396a396e228cc5a4fc"
BRANCH = "release/review-support-20261228"
ISSUED = "4335551267d61f05e3c73b91538c36c67274ab4f"
PREVIOUS = {"017": "mills-14-extremizers-v1.0.5", "019": "six-point-reflections-v2.0.5",
            "021": "bala-row-periods-v1.0.4"}
PAPERS = tuple(PREVIOUS)
PREVIOUS_PDF = {"017": "9ac8e2ca1ae7d7d3d91e3528ff7dd374711bb50f7d79ca53cc0d0af57777468e",
                "019": "e5f8712f2da7500bbc6e83d5ee7bbcc412d5c31d317035216465e7bb897579ef",
                "021": "135933683ad4c29beb81e101c9ecdc42d50fd69ddad9821ab0bd5a5bb042814e"}
# Full path, mode and object maps. The first map is for the cited proof,
# the second for the issued article. No such difference is allowed in this batch.
SCOPES = {
    "017": ("a07b2dc5bb03f3f2671cfcca8c937a6ad4a937ae29aba624480ed8d4ce06bde2",) * 2,
    "019": ("d945b063eedad984a20a5b67a02dc399dfbb5c57ce2eeff8772b507fc82e650f",
            "c5d00c7671e6d3e6d8e304c252bc524d05febe03529493ffd74f5d6139d23f44"),
    "021": ("c412e3239d50e51507cd3a24301c764f905eabed5d9ed27ce19ca5fc370f982e",
            "11464186b93afa5b04b28ce5ad46e2f6e30610ca3029bcb3d5be9b1681afeab1"),
}
NAMES = {"017": 4, "019": 44, "021": 17}
TABLE_PAGES = {"017": (6,), "019": (1, 2, 4, 5, 5, 6), "021": (2, 5, 6, 7)}
RELEASE_DATE = "28 December 2026"
GATE = "tools/verify_review.py"
WORKFLOW = ".github/workflows/review-editions.yml"
WORKFLOW_SHA = "e7c6f08a0dc16fe6843ef2b917558e5afeef1021d8d94a5d9730e29ec215bfff"
SERIES = "editions/series.json"
AUX = {"017": "proof.tex", "019": "winners.tex", "021": "shortening.tex"}
TEXT = {
    "017/paper/paper.tex": "431a55f27ec1b5dfffdc4940d2352bf0a5cb8d2ebd3c16af0d673943228434c3", "017/paper/proof.tex": "b4dbe0cfffd7890f2e6f1ba2f9bfb980fd66208ce256317d69cc6b13ae3af7e9",
    "019/paper/paper.tex": "980fa3dbb2678372724d561f07d4207a68f01e08fd20a6c7c89ab33d1d752b7d", "021/paper/paper.tex": "a200a02d54c258a452151e50b2900ffdf85afba7080828b8fe9d30cdaeb2a263",
    "021/paper/shortening.tex": "6c4940dbfcde9ebaa6d130ad2210fd6a6dca2d019ae3a9782c359ad0430687d2",
}
READERS = {
    "017/README.md": "a368d36f2d084ac59bec89c1a4feeff1d785326eb8ddb86d8481de4f0dee7b59", "019/README.md": "3529ef7a5ffc8d74dbae02fa23b19dc19847dcfc4e3e691c29e9d4fa67dee754", "019/GUIDE.md": "0eccafb2476421aaef9b12f61302761ecf0f41cb8f79dc8cf700206f7d642395",
    "021/README.md": "90102fd0781bad0c771a07f5cac7338e7622a51ef72ef4cee40a161710ec1dc9",
}
BUILD = {
    "019/paper/build.py": "2f24948caf128fee9cfcfeeada0f960dbbf0f412f7703ac35131c843efc577ed", "019/paper/check_paper.py": "3fa7f403f25112e71c796b060817083cd4cea2066c40c8fdaddc931934bb93d0",
    "019/paper/BUILD.md": "d5d9d256e1e833cfc0b67e0b0d40588e5761e2c48c89898eb216ad7fa02c8237",
}
PRIMES_CAPTION = '\\datahead{tab:primes}{Minimum score and number of minimizing affine classes of admissible six-sets.}'
BIB = {n: {"paper/references.bib"} for n in PAPERS}
BIB["017"].add("paper/paper.bbl")
CLAIMS = re.compile(r"\\begin\{(theorem|lemma|corollary|proposition|definition|example)\}(.*?)\\end\{\1\}", re.S)


def editable(number):
    paths = {p[4:] for p in TEXT | READERS | BUILD if p.startswith(number + "/")}
    return paths | BIB[number] | {"CITATION.cff", "PUBLICATION.md", "paper/paper.pdf"}


def unique(pairs):
    require(len(dict(pairs)) == len(pairs), "Duplicate JSON key")
    return dict(pairs)


def read(rev, name):
    return json.loads(git("show", rev + ":" + name), object_pairs_hook=unique)


def snapshot(staged):
    require(re.fullmatch("[0-9a-f]{40}", BASE), "Supply the full reviewed base commit")
    head = git("rev-parse", "--verify", "HEAD").decode().strip()
    if staged:
        require(head == BASE, "Stage the batch on its reviewed parent")
        files = {}
        for line in git("ls-files", "--stage", "-z").decode().split("\0"):
            if line:
                meta, path = line.split("\t", 1)
                mode, oid, level = meta.split()
                require(level == "0" and path not in files, "Unmerged index")
                files[path] = mode + ":" + oid
        rev = ""
    else:
        require(head == os.environ.get("GITHUB_SHA", head), "Wrong checkout")
        ref = "refs/heads/" + BRANCH
        require(os.environ.get("GITHUB_REF", ref) == ref, "Wrong release branch")
        require(git("show", "-s", "--format=%P", head).decode().strip() == BASE, "Wrong sole parent")
        rev, files = head, tree(head)
    base = tree(BASE)
    require(not base.keys() - files.keys(), "Deleted path")
    changes = {p: value for p, value in files.items() if value != base.get(p)}
    require(all(x.startswith("100644:") for x in changes.values()), "Unexpected mode")
    require({GATE, WORKFLOW, SERIES} <= changes.keys(), "Missing batch controls")
    require(sha256(git("show", rev + ":" + WORKFLOW)).hexdigest() == WORKFLOW_SHA, "Workflow drift")
    source = git("show", rev + ":" + GATE)
    require(Path(__file__).read_bytes().replace(b"\r\n", b"\n") == source, "Unstaged checker")
    masked, count = re.subn(rb'(?m)^(REVIEWED = ")(?:PENDING|[0-9a-f]{64})"$', rb'\1PENDING"', source)
    require(count == 1, "Expected one review digest field")
    changes[GATE] = sha256(masked).hexdigest()
    return rev, files, changes


def editions(rev, files, changes):
    old, new = read(BASE, SERIES), read(rev, SERIES)
    catalogue = read(BASE, "docs/catalogue.json")["papers"]
    allowed = {GATE, WORKFLOW, SERIES, "README.md", "problems/README.md", "editions/README.md"}
    helpers = ["tools/verify_series.py", TOOLS + "check_edition.py", TOOLS + "referee_statements.py",
               TOOLS + "formal_gate.py", TOOLS.removesuffix("scripts/") + "assets/manuscript.tex"]
    for path in helpers:
        require(files[path] == tree(ISSUED)[path], f"Review dependency drift: {path}")
        require(Path(path).read_bytes().replace(b"\r\n", b"\n") == git("show", rev + ":" + path),
                f"Unstaged dependency: {path}")
    for number in PAPERS:
        info = catalogue[number]
        prior, commit = info["tag"], info["release_commit"]
        require((prior, commit) == (PREVIOUS[number], ISSUED), f"Wrong predecessor for {number}")
        require(git("rev-parse", "--verify", f"refs/tags/{prior}^{{commit}}").decode().strip() == commit,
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
        issued = tree(commit)
        paths = {p for p in issued if p.startswith(folder)}
        require(paths == {p for p in files if p.startswith(folder)}
                and all(files[p][:7] == issued[p][:7] == "100644:" for p in paths), f"{tag} file inventory")
        require(all(files[folder+p] == issued[folder+p] for p in BIB[number]), f"{tag} bibliography")
        pdf = sha256(git("show", rev + ":" + folder + "paper/paper.pdf")).hexdigest()
        require(pdf != row["pdf_sha256"] and type(new[tag]["pages"]) is int
                and new[tag]["pages"] == row["pages"], f"Check the new PDF for {tag}")
        old[tag] = dict(row, predecessor=prior, version=tag.rsplit("-v", 1)[1],
                        pdf_sha256=pdf, pages=new[tag]["pages"])
        yield number, tag, old[tag]
    require(fingerprint(new) == fingerprint(old), "Series history, scope or proof reference changed")
    require(not changes.keys() - allowed, f"Unexpected edits: {sorted(changes.keys() - allowed)}")


def proof(number, tag, row, files, file):
    folder = row["folder"] + "/"
    rev = row["proof_revision"]
    extra = {"017": set(), "019": {"tools/reader_evidence.py", folder + "paper/winners.tex"},
             "021": {"tools/archive-scope.json"}}[number]

    def inputs(objects):
        chosen = selected(objects, number, row)
        chosen.update((k, v) for k, v in objects.items() if k in extra or
                      (k.startswith(folder) and not k.startswith(folder + "paper/")
                       and k[len(folder):] not in {"CITATION.cff", "README.md", "PUBLICATION.md", "GUIDE.md"}))
        return chosen

    original, issued = inputs(tree(rev)), inputs(tree(ISSUED))
    require((fingerprint(original), fingerprint(issued)) == SCOPES[number], f"{tag} proof history")
    require(inputs(files) == inputs(tree(BASE)) == issued, f"{tag} proof input drift")
    raw = file("formal/theorem-contracts.json")
    require(row["inventory"] == folder + "formal/theorem-contracts.json"
            and sha256(raw).hexdigest() == row["inventory_sha256"], f"{tag} inventory digest")
    with TemporaryDirectory() as tmp:
        problem = Path(tmp) / row["folder"]
        (problem / "formal").mkdir(parents=True)
        (problem / "formal/theorem-contracts.json").write_bytes(raw)
        (problem / "Statement.lean").write_bytes(file("Statement.lean"))
        _, _, claims = check_statement(problem)
    require(claims == json.loads(raw, object_pairs_hook=unique)["claims"]
            and len(claims) == len({c["theorem"] for c in claims}) == len({c["id"] for c in claims})
            == row["contracts"] == NAMES[number], f"{tag} statement list")
    print(tag, rev, len(claims), "exact propositions", row["primary_url"])


FILE_COMMAND = re.compile(
    r"\\(?:input|@{1,2}input|include|includeonly|includegraphics|import|subfile|verbatiminput|"
    r"lstinputlisting|InputIfFileExists|openin|addbibresource|bibliography(?:style)?)"
    r"(?![a-zA-Z@])(?:\{[^{}]*\})?")
IMPORTS = re.compile(r"\\csname.*?\\endcsname|\\(?:documentclass|usepackage|RequirePackage|IfFileExists)"
                     r"\s*(?:\[[^]]*\]\s*)?\{[^{}]*\}", re.S)
BOUNDARY = re.compile(r"\\(?:begin|end)\s*\{\s*(?:theorem|lemma|corollary|proposition|definition|example)\*?\s*\}")


# Inclusive line ranges in the immutable predecessor only. Each entry moves
# one caption directly before its original rows. Only the first caption changes.
MOVES = {
    ("017", "proof.tex"): ((180, 185, 186, "masks"),),
    ("019", "paper.tex"): ((100, 106, 110, "primes"), (156, 162, 163, "projection"), (240, 250, 251, "del")),
    ("021", "paper.tex"): ((191, 201, 202, "rows"), (341, 351, 352, "five")),
    ("021", "shortening.tex"): ((10, 16, 21, "conditions"), (119, 126, 127, "thirty")),
}
KINDS = {"017": ["theorem", "corollary"], "019": ["theorem", "lemma", "theorem"],
         "021": ["theorem", "lemma", "theorem", "theorem", "theorem"]}
FIGURE = re.compile(r"\\begin\{picture\}.*?\\end\{picture\}", re.S)
MATH = re.compile(r"\\\[.*?\\\]|\\begin\{(tabular|array|equation|align|gathered)\*?\}.*?\\end\{\1\*?\}", re.S)
LABEL = re.compile(r"\\label\{[^{}]+\}|\\(?:datatitle|datahead|figtitle)\{(?:tab|fig):[^{}]+\}")


def layout(number, preamble):
    """Only these counter-placement and typesetting changes precede the text."""
    if number == "019":
        return preamble.replace(
            r"""\newcommand{\datatitle}[2]{\par\smallskip\refstepcounter{table}\label{#1}%
  \noindent{\normalfont\small\textbf{Table~\thetable.} #2\par}\smallskip}""",
            r"""\newcommand{\datahead}[2]{\par\medskip\refstepcounter{table}\label{#1}%
  \noindent{\normalfont\small\textbf{Table~\thetable.} #2}}
\newcommand{\datatitle}[2]{\datahead{#1}{#2}\par\smallskip}""")
    if number == "021":
        preamble = preamble.replace(r"\newcommand{\lcm}{\operatorname{lcm}}", r"\DeclareMathOperator*{\lcm}{lcm}")
    return preamble.replace(
        r"""\newcommand{\figtitle}[2]{\par\smallskip\refstepcounter{figure}\label{#1}%
  \noindent{\normalfont\small\textbf{Figure~\thefigure.} #2\par}\medskip}""",
        r"""\newcommand{\figtitle}[1]{\par\smallskip
  \noindent{\normalfont\small\textbf{Figure~\thefigure.} #1\par}\medskip}""")


def corrected(number, name, prior, current, caption):
    """Reconstruct the expected protected blocks from the immutable numbered sources."""
    lines = prior.splitlines(keepends=True)
    if (number, name) == ("017", "paper.tex"):
        old = "their distinct intersecting incidence patterns"
        require(prior.count(old) == 1 and "distinct nonempty subsets" in current, "017 scope")
        prior = prior.replace(old, "their distinct nonempty intersecting incidence patterns")
    if (number, name) == ("017", "proof.tex"):
        # The hypothesis already in force in the issued proof now scopes both clauses of (4).
        scope = r"Call $P$ \emph{compatible} if it meets every member of $\mathcal B$."
        require(current.count(scope) == 1 and scope + " We prove\n" + lines[149] in current, "017 compatibility")
        prior = prior.replace("".join(lines[150:154]),
            r""" P\text{ compatible}\quad\Longrightarrow\quad
 \bigl[c(P)\ge21\ \text{ and }\ (c(P)=21\iff P\in\mathcal B)\bigr].
""")
        prior = prior.replace(lines[103], r"""\put(97,32){\PLpaint{hot}{\linethickness{.7pt}\framebox(27,23){}}}
\put(196,32){\PLpaint{hot}{\linethickness{.7pt}\framebox(32,23){}}}
""" + lines[103])
    if (number, name) == ("019", "paper.tex"):
        prior = prior.replace("Form&Six labels&Lines&Lists", "Form&Six labels&Retained lines&Lists")
        prior = prior.replace(lines[268],
            r"\datatitle{tab:forms}{Counts by form in Algorithm~\ref{alg:lines}. Duplicate lists are removed within each form.}" + "\n")
    if (number, name) == ("021", "paper.tex"):
        prior = prior.replace(r"\PLbar{53}", r"\PLbar{53.5}").replace(r"\PLbar{233}", r"\PLbar{233.5}")
        prior = prior.replace("{5 steps}", "{period 5}").replace("{10 steps}", "{period 10}")
    if (number, name) in {("017", "proof.tex"), ("021", "paper.tex")}:
        key = "fig:transversal" if number == "017" else "fig:period"
        picture = lines[90] if number == "017" else "".join(lines[356:359])
        anchor = r"\refstepcounter{figure}\label{" + key + "}%\n" + picture
        require(current.count(anchor) == 1, f"{number} figure anchor")
        prior = prior.replace(picture, anchor).replace(r"\figtitle{" + key + "}", r"\figtitle")
    for start, end, title, key in MOVES.get((number, name), ()):
        rows = "".join(lines[start-1:end])
        old = "".join(lines[title-1:title + int(key == "masks")])
        label = r"\datatitle{tab:" + key + "}"
        new = caption + "\n" if key == "primes" else old
        if number == "019":
            new = new.replace(r"\datatitle", r"\datahead")
        require(prior.count(old) == prior.count(rows) == 1 and old.startswith(label), f"{key} issued table")
        require(current.count("{tab:" + key + "}{") == current.count(rows) == current.count(new + rows) == 1,
                f"{key} caption and rows")
        prior = prior.replace(old, "").replace(rows, new + rows)
    return prior


def protected(number, name, prior, current, caption):
    expected = corrected(number, name, prior, current, caption)
    if name == "paper.tex":
        prefix, start, rest = expected.partition(r"\begin{document}")
        expected = layout(number, prefix) + start + rest

    def parts(tex):
        active = re.sub(r"(?<!\\)%[^\n]*", "", tex)
        body = edition.manuscript_body(tex)
        claims = CLAIMS.findall(tex)
        require(claims == CLAIMS.findall(body) and len(BOUNDARY.findall(active)) == 2*len(claims),
                f"{number}/{name} inactive or malformed statement")
        figures = FIGURE.findall(body)
        if (number, name) == ("021", "paper.tex"):
            require(len(figures) == 1, "021 period diagram")
        return (claims, [m[0] for m in MATH.finditer(body)], figures, LABEL.findall(body),
                FILE_COMMAND.findall(active), IMPORTS.findall(active),
                re.findall(r"\\(?:if\w*|else|fi|endinput|begin\{document\}|end\{document\})", active))

    require(parts(current) == parts(expected), f"{number}/{name} statement, data, diagram or input drift")
    return expected


def sources(number, tag, file, preview=False):
    prior = PREVIOUS[number]
    old = file("paper/paper.tex", ISSUED).decode()
    tex = file("paper/paper.tex").decode()
    aux = AUX[number]
    secondary = file("paper/" + aux).decode()
    marker = r"\newcommand{\PLversion}{"
    preamble = old.partition(r"\begin{document}")[0].replace(prior, tag).replace("19 December 2026", RELEASE_DATE)
    preamble = preamble.replace(marker + prior.rsplit("-v", 1)[1], marker + tag.rsplit("-v", 1)[1])
    require(tex.partition(r"\begin{document}")[0] == layout(number, preamble) and prior not in tex and tag in tex,
            f"{tag} preamble or release reference")
    credit = "Gemini Neon reviewed the mathematics and presentation of version " + prior.split("-v")[-1] + "."
    require(tex.replace("~", " ").count(credit) == tex.count("Gemini Neon") == 1, f"{tag} predecessor credit")
    caption = ""
    if number == "019":
        titles = re.findall(r"(?m)^\\datahead\{tab:primes\}\{[^\n]+\}$", tex)
        require(len(titles) == 1 and all(x in titles[0].lower() for x in ("admissible", "minimizing")),
                "019 scope of Table 1")
        caption = titles[0]
        if preview:
            print("PRIMES_CAPTION =", repr(caption))
        else:
            require(caption == PRIMES_CAPTION, "Unreviewed 019 caption")
    main = protected(number, "paper.tex", old, tex, caption)
    other = protected(number, aux, file("paper/" + aux, ISSUED).decode(), secondary, caption)
    command = r"\input{" + (aux if number == "019" else aux.removesuffix(".tex")) + "}"
    require(main.count(command) == tex.count(command) == 1, f"{tag} inclusion")
    claims = CLAIMS.findall(edition.manuscript_body(main.replace(command, other)))
    require([kind for kind, _ in claims] == KINDS[number], f"{tag} statement order")
    return tex, claims


def scripts(file):
    def text(name, rev=None):
        return (file("paper/" + name, rev) if rev else file("paper/" + name)).decode()

    require(text("build.py") == text("build.py", ISSUED).replace('EPOCH = "1797681600"', 'EPOCH = "1798459200"'),
            "019 build change other than date")
    check = text("check_paper.py")
    lines = text("check_paper.py", ISSUED).splitlines(keepends=True)
    # Protect the literal evidence pins, computations, links and prior cases.
    # Changed edition gates and closing prose checks are also reviewed as a separate file.
    cursor = 0
    for start, end in ((1, 28), (32, 109), (111, 130), (132, 134), (136, 162), (164, 168),
                       (180, 268), (270, len(lines))):
        chunk = "".join(lines[start-1:end])
        require(check.count(chunk) == 1 and check.find(chunk) >= cursor, f"019 reader lines {start}-{end}")
        cursor = check.index(chunk) + len(chunk)
    require(cursor == len(check) and check.startswith(lines[0]) and 'default="2.0.6"' in check
            and re.search(r'"2\.0\.6":\s*\("28 December 2026",\s*"2\.0\.6"\)', check)
            and check.count("1,723 normalized lists") >= 1 and "665 ordered lists" in check,
            "019 reader version or counts")
    guide = text("BUILD.md")
    require(all(key in guide for key in ("2.0.6", RELEASE_DATE, "1798459200",
            "6ffe055852f8faf66c0acbe1a7fb27f87b869a90bad1204f3bf4d9683f597c7c")), "019 build guide")


def reviewed(number, file, preview):
    for group, pins in (("TEXT", TEXT), ("READERS", READERS), ("BUILD", BUILD)):
        for key, expected in pins.items():
            if key[:3] != number:
                continue
            path = key[4:]
            data = file(path)
            actual = sha256(data).hexdigest()
            if preview:
                before = file(path, ISSUED).decode().splitlines(True)
                print("".join(difflib.unified_diff(before, data.decode().splitlines(True), PREVIOUS[number], key)))
                print(group, key, actual)
            else:
                require(actual == expected, f"Unreviewed {group} {key}")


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
    require(prior not in readme, f"{tag} stale README")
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
        citations = re.findall(r"\\cite(?:\[[^\]]*\])?\{([^{}]+)\}", tex)
        keys = {key.strip() for group in citations for key in group.split(",")}
        items = re.findall(r"\\bibitem\{([^{}]+)\}", generated.decode())
        require(generated.count(br"\begin{thebibliography}") == 1
                and generated.rstrip().endswith(br"\end{thebibliography}")
                and keys and sorted(keys) == sorted(items), f"{tag} generated bibliography entries")


# Compact PDFium probes from data, independent of the hyperlink names.
# The first and last masks, cutoffs and other representative rows must
# be visible below their own caption on the specified page.
ROWS = {
    "017": (("7680,2209,4152", "8777,12295,10400"),),
    "019": (("mp18212321242525252626262626", "cp1141264386554"),
            ("0,1,3,x,y≥22≤27", "0,1,x,x+2,y≥22≤24"),
            ("1918(0,1,3,12,14,15)", "2321(0,1,3,4,11,16)"),
            ("3714,17,26,19,25,0", "430,3,12,5,11,25"),
            ("14141129328", "023201118120"),
            ("A0,1,x,x+1,y,y+2272223", "B0,1,x,x+2,y,y+2285927")),
    "021": (("1224241,3|17,15,1,15", "2365031,11,51"), ("53221", "12558505025"),
            ("1−2z2z2+2z+1", "32−4z8z2−4z+1"), ("5312", "13212581530")),
}


def annotations(raw, number, require_rows=False):
    import pypdf
    import pypdfium2 as pdf

    doc = pypdf.PdfReader(io.BytesIO(raw), strict=True)
    names, targets, uris = doc.named_destinations, {}, Counter()
    pages = {k: doc.get_destination_page_number(d) + 1 for k, d in names.items()}
    require(all(1 <= p <= len(doc.pages) for p in pages.values()), f"{number} invalid named destination")
    for i, page in enumerate(doc.pages, 1):
        for ref in page.get("/Annots", []):
            link = ref.get_object()
            action = link.get("/A", {})
            if action.get("/S") == "/URI":
                uris[str(action["/URI"])] += 1
                continue
            key = action.get("/D", link.get("/Dest"))
            require(key in names and action.get("/S") in (None, "/GoTo"), f"{number} broken destination {key!r}")
            targets.setdefault(str(key), []).append((i, pages[key]))
    require(set(uris) == edition.pdf_uris(raw), f"{number} URI reader disagreement")
    tables = {f"table.{k}": p for k, p in enumerate(TABLE_PAGES[number], 1)}
    require({k for k in targets if k.startswith("table.")} == tables.keys(), f"{number} linked tables")
    heights = {}
    with pdf.PdfDocument(raw) as view:
        for k, p in tables.items():
            dest = names[k]
            require(doc.get_destination_page_number(dest) == p-1 and dest.top is not None,
                    f"{number} destination page for {k}")
            y = float(dest.top)
            text = view[p-1].get_textpage().get_text_bounded(0, y-42, 612, y+2)
            require("Table " + k.split(".")[1] + "." in " ".join(text.split()), f"{number} caption at {k}")
            if require_rows:
                first, last = ROWS[number][int(k.split(".")[1])-1]
                window = view[p-1].get_textpage().get_text_bounded(0, max(0, y-178), 612, y+2)
                snippet = "".join(window.split())
                require(0 <= snippet.find(first) < snippet.find(last), f"{number} rows below {k}")
            heights[k] = y
    return uris, targets, heights


def link_check(number, tag, before, after):
    urls, targets, old = before
    actual, links, new = after
    require(Counter(url.replace(PREVIOUS[number], tag) for url in urls.elements()) == actual,
            f"{tag} changed URL set or multiplicity")
    # pdfTeX and XeTeX hyperref number these destinations differently.
    alias = {"017": {"equation.2.1": "equation.1", "equation.2.2": "equation.2",
                     "equation.2.3": "equation.3", "equation.4.4": "equation.4"},
             "019": {}, "021": {"theorem.2": "lemma.2"}}[number]
    expected = {alias.get(k, k): Counter(hits) for k, hits in targets.items()}
    additions = {"017": [("corollary.2", 7, 6)], "019": [],
                 "021": [("cite.li", 2, 9), ("lemma.2", 2, 3), ("lemma.2", 8, 3)]}
    for key, src, dst in additions[number]:
        expected.setdefault(key, Counter())[src, dst] += 1
    require(expected == {k: Counter(hits) for k, hits in links.items()}, f"{tag} missing or moved internal links")
    for k in {"017": (1,), "019": (1, 2, 5), "021": (1, 2, 3, 4)}[number]:
        key = f"table.{k}"
        require(new[key] > old[key], f"{tag} {key} destination must move up")


def check_pdf(number, tag, row, file, header, url):
    raw = file("paper/paper.pdf")
    link_check(number, tag, annotations(file("paper/paper.pdf", ISSUED), number), annotations(raw, number, True))
    pages, metadata = edition.extract(raw)
    issues = (edition.inspect(pages, metadata, row["version"]) + edition.series_pdf(raw, header)
              + edition.presentation_pdf(pages, url) + edition.compact_pdf(pages, edition.pdf_uris(raw), url))
    require(len(pages) == row["pages"] and metadata["Title"] == row["title"] and not issues,
            f"{tag} PDF title, page count or layout: {issues}")
    return raw, pages


def article(number, tag, row, file, build=False, preview=False):
    tex, claims = sources(number, tag, file, preview)
    date, = re.findall(r"(?m)^\\date\{(.+?)\}$", tex)
    url = records(number, tag, row, ISSUED, file, date)
    if number == "019":
        scripts(file)
    reviewed(number, file, preview)
    with TemporaryDirectory() as tmp:
        work = Path(tmp).resolve()
        for name in ("paper.tex", AUX[number], "references.bib"):
            (work / name).write_bytes(file("paper/" + name))
        body = edition.manuscript_body(tex, work)
        require(CLAIMS.findall(body) == claims, f"{tag} statement expansion")
        header = edition.series_source(tex, number, row["version"], tag, work)
        edition.presentation_source(tex, work)
        if not build:
            return
        raw, pages = check_pdf(number, tag, row, file, header, url)
        latex = ["pdflatex", "-recorder", "-no-shell-escape", "-halt-on-error", "-interaction=nonstopmode", "paper"]
        expected = {work / "paper.tex", work / AUX[number]}
        bbl = work / "paper.bbl"
        for command in (latex, ["bibtex", "paper"], latex, latex, latex):
            env = dict(os.environ, max_print_line="79") if command[0] == "bibtex" else os.environ
            run = subprocess.run(command, cwd=work, env=env, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
            require(not run.returncode, f"{tag} {run.stdout[-2000:].decode(errors='replace')}")
            if command[0] == "bibtex":
                check_bbl(number, tag, file, ISSUED, body, bbl.read_bytes())
                expected.add(bbl)
            else:
                check_recorder(work, expected, tag)
        logs = "\n".join((work / name).read_text(errors="replace") for name in ("paper.log", "paper.blg"))
        errors = re.findall(r"(?im)^.*(?:overfull \\[hv]box|undefined (?:references|citations)|missing character|"
                            r"(?:Citation|Reference) .* undefined|Warning--|labels may have changed).*$", logs)
        rebuilt = (work / "paper.pdf").read_bytes()
        require(not errors and edition.pdf_uris(rebuilt) == edition.pdf_uris(raw), f"{tag} rebuild or URLs: {errors}")
        pages2, metadata2 = edition.extract(rebuilt)
        require(len(pages2) == len(pages) and metadata2["Title"] == row["title"]
                and all(row["version"] in p for p in pages2), f"{tag} rebuilt pages or metadata")
        print(tag, row["pdf_sha256"], "committed PDF checked, sources rebuilt separately")


def check(stage):
    staged = stage in ("inspect", "digest")
    rev, files, changes = snapshot(staged)
    digest = fingerprint([BASE, PAPERS, changes])
    if not staged:
        require(REVIEWED == digest, f"Unreviewed change at {rev}")
    for n, tag, row in list(editions(rev, files, changes)):
        def file(name, at=rev):
            return git("show", at + ":" + row["folder"] + "/" + name)

        proof(n, tag, row, files, file)
        article(n, tag, row, file, stage == "manuscripts", stage == "inspect")
    if stage == "inspect":
        print("Proposed changes only. Inspect the complete staged diff and rendered papers before binding.")
    elif stage == "digest":
        print(*sorted(changes), digest, sep="\n")
    else:
        print(f"PASS {stage} at {rev}. No Lean replay.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("stage", choices=("inspect", "digest", "proof", "manuscripts"))
    check(parser.parse_args().stage)
