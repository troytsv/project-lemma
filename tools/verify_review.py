"""Compare the table revisions with the issued papers and the original proof inputs.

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


BASE = "91d97ebc8cbb9b09a798ef909a77c9942b492e62"
REVIEWED = "62838a36e5733b6f7bf1c6f59b9724429da48849efe8308b47448ccdebd577b3"
BRANCH = "release/review-tables-20261228"
ISSUED = "4335551267d61f05e3c73b91538c36c67274ab4f"
PREVIOUS = {"012": "simple-four-design-v1.0.5", "025": "seven-eight-zebra-paths-v1.0.3"}
PAPERS = tuple(PREVIOUS)
PREVIOUS_PDF = {
    "012": "87ef693f518f0cab0b26b51cd44d5467034e5523b2c1cebda69b2af5f98829e7",
    "025": "12ea7073392cc2a7c8e614d313bb2f9f0995a8c9404db3d8ed8c008c241a8360",
}
PROPOSED_PDF = {
    "012": "34947fb2d1c2e6afc50d058a50f51e7106c6208f0cb6e5d1a487ead773aaf43d",
    "025": "2c02613c1e356f4f44434525314b37f9280b3ecc83e2f2f061e310f221da38af",
}
# The path, mode and blob map is identical at proof and edition, including
# incidence checks, construction data, audit inputs and the earlier workflows.
SCOPES = {
    "012": "2a8f93e29df416875d5180979febc5fe4ca3a36d537dd8f4db01a060ebc3bae8",
    "025": "c2087d21d382b08b382049f9d018c99d288771d3dc0de5604613f9690207fa5a",
}
NAMES = {"012": 14, "025": 10}
TABLE_PAGES = {"012": (3, 4, 4), "025": (1, 1, 4, 4, 5, 6, 6)}
RELEASE_DATE = "28 December 2026"
GATE = "tools/verify_review.py"
WORKFLOW = ".github/workflows/review-editions.yml"
WORKFLOW_SHA = "f14f9b9e48141ff0fab6af94f6bbb972809affbf8f64b91f8aab6cc50fda4372"
SERIES = "editions/series.json"
AUX = {"012": ("host-parity.tex",),
       "025": ("ladders.tex", "covers.tex", "insert.tex", "switch.tex", "seven.tex", "eight.tex")}
TEXT = {
    "012/paper/paper.tex": "f5c4d1a18d897cfffa174e488886fd1d2a551afc990a51079909aee9da855732", "012/paper/host-parity.tex": "4f8400dd931da0e9d7f9846608a2d157e158085e90aa67f03fdd6734181266a0",
    "025/paper/paper.tex": "dd596f06852e722b39fbbc8207a159328db2ce65e1d6f706b15d74980ba0727a",
}
READERS = {
    "012/README.md": "4c45f5cf79030bfb9ff4a9a41500e4b1fee8e66f9d8812c85830a5ea65d5234a", "012/PUBLICATION.md": "f9969e9e41d276ce4cf1aee2c43fc795b4e52239ce3033a9cd2d7afc12299c14",
    "025/README.md": "9bf6f1cf9c3cc024532d204a9584eaa9e1690fbcd1058e0e48f3a3588a87d590", "025/PUBLICATION.md": "9517b9d80bfb65e0ec467f25f415ab4b20048f239c3013b469b0d3c4470bfe18",
    # Absent from the issued paper. Bind "ABSENT" or the inspected file's exact SHA-256.
    "025/GUIDE.md": "ABSENT",
}
BUILD = {"025/paper/readback.py": "872e8db8c9879e8ee074531d37eeaccb3d42a14054f29677025bb61899f516db"}
BIB = {n: {"paper/references.bib"} for n in PAPERS}
CLAIMS = re.compile(r"\\begin\{(theorem|lemma|corollary|proposition|definition|example)\}(.*?)\\end\{\1\}", re.S)
SUPPLEMENT = "980b9d28f346a3e7cdcf3586d191fb774d087e0d"
SUPPORT = "tools/verification/statements-20261227/"
RECEIPT = "docs/verification/receipts/simple-four-design-v1.0.5.json"
# Comparing to the parent alone cannot detect a stale or damaged receipt inherited from it.
RECEIPT_HASH = {
    "012": "c9810c639c188130c30d8c7b180365acff392bbaf28b7b8523131fd8bedf995d",
    "025": "790a3a6159d2ad7a24603afbe9ff4f6e6501d57475a7e0fbeaf49995cf88ec2a",
}
RESULTS_SHA = "b7c415cf82c06ab6863d65bca946b6df214260c5b02d2bbcd61b9c1eef41fd60"


def editable(number):
    paths = {p[4:] for p in TEXT | READERS | BUILD if p.startswith(number + "/")}
    # The public parent can still carry the older line grouping in both path tables.
    # Only the exact issued text can be restored, even with a fresh review digest.
    if number == "025":
        paths |= {"paper/seven.tex", "paper/eight.tex"}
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
        receipt = "docs/verification/receipts/" + prior + ".json"
        require(files.get(receipt) == tree(BASE).get(receipt) and receipt in files
                and sha256(git("show", BASE + ":" + receipt)).hexdigest() == RECEIPT_HASH[number],
                f"{number} historical receipt changed")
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
        if number == "025" and folder + "GUIDE.md" in files:
            require(folder + "GUIDE.md" not in paths, "Unexpected predecessor guide")
            paths.add(folder + "GUIDE.md")
        require(paths == {p for p in files if p.startswith(folder)}
                and all(files[p].startswith("100644:") for p in paths), f"{tag} file inventory")
        require(all(files[folder+p] == issued[folder+p] for p in BIB[number]), f"{tag} bibliography")
        if number == "025":
            for name in AUX[number]:
                path = folder + "paper/" + name
                require(files[path] == issued[path], f"{tag} witness source {name}")
        pdf = sha256(git("show", rev + ":" + folder + "paper/paper.pdf")).hexdigest()
        require(pdf == PROPOSED_PDF[number] != row["pdf_sha256"] and type(new[tag]["pages"]) is int
                and new[tag]["pages"] == row["pages"], f"Check the new PDF for {tag}")
        old[tag] = dict(row, predecessor=prior, version=tag.rsplit("-v", 1)[1],
                        pdf_sha256=pdf, pages=new[tag]["pages"])
        yield number, tag, old[tag]
    require(fingerprint(new) == fingerprint(old), "Series history, scope or proof reference changed")
    require(not changes.keys() - allowed, f"Unexpected edits: {sorted(changes.keys() - allowed)}")


def supplemental(files, row, claims):
    """Keep the separately tested 012 edition and each altered type attached to its original test."""
    paths = lambda entries: {k: v for k, v in entries.items() if k.startswith(SUPPORT)}
    original = paths(tree(SUPPLEMENT))
    require(len(original) == 5 and original == paths(tree(BASE)) == paths(files)
            and files[RECEIPT] == tree(BASE)[RECEIPT], "012 separate control files")
    record = read(BASE, RECEIPT)
    controls = record["supplement"]["controls"]
    prior = PREVIOUS["012"]
    require(controls["tested_tag"] == record["tag"] == prior and controls["commit"] == SUPPLEMENT
            and record["release_commit"] == ISSUED and record["contracts"]["claims"] == claims
            and record["pdf_sha256"] == PREVIOUS_PDF["012"]
            and record["contracts"]["sha256"] == row["inventory_sha256"]
            and record["proof_revision"] == row["proof_revision"], "012 control attribution")
    raw = git("show", BASE + ":" + SUPPORT + "results.json")
    require(sha256(raw).hexdigest() == controls["results_sha256"] == RESULTS_SHA, "012 control receipt")
    results = json.loads(raw, object_pairs_hook=unique)
    for name, digest in results["inputs_sha256"].items():
        require(sha256(git("show", BASE + ":" + SUPPORT + name)).hexdigest() == digest,
                f"012 control input {name}")
    verified = results["verified"]["012"]
    sizes = [4, 1, 2, 2, 3, 2]
    require(verified["tag"] == prior and verified["proof_revision"] == row["proof_revision"]
            and verified["changes_rejected"] == verified["original_matches"] == controls["count"] == len(claims)
            and [len(b["checks"]) for b in verified["batches"]] == sizes, "012 batch evidence")
    edits = read(BASE, SUPPORT + "changes.json")["012"]
    checks = [c for b in verified["batches"] for c in b["checks"]]
    require(set(edits) == {c["id"] for c in claims}, "012 control names")
    for c, got in zip(claims, checks, strict=True):
        key = c["id"]
        old, new, *equivalent = edits[key]
        text = equivalent[0] if equivalent else c["type"]
        require((key, c["theorem"]) == (got["id"], got["theorem"])
                and len(equivalent) <= 1 and old != new and text.count(old) == 1
                and sha256(text.replace(old, new).encode()).hexdigest() == got["changed_sha256"],
                f"012 control mismatch at {key}")
    print(prior, "preserved 14 separate altered-type checks", results["linux"]["url"])


def proof(number, tag, row, files, file):
    folder = row["folder"] + "/"
    rev = row["proof_revision"]
    extra = set() if number == "012" else {
        ".gitattributes", "tools/package_release.py", "tools/archive-scope.json", TOOLS + "audit_release.py",
    }

    def inputs(objects):
        chosen = selected(objects, number, row)
        chosen.update((k, v) for k, v in objects.items() if k in extra or
                      (k.startswith(folder) and not k.startswith(folder + "paper/")
                       and k[len(folder):] not in {"CITATION.cff", "README.md", "PUBLICATION.md", "GUIDE.md"}))
        return chosen

    original, issued = inputs(tree(rev)), inputs(tree(ISSUED))
    require(original == issued and fingerprint(issued) == SCOPES[number], f"{tag} proof history")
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
    if number == "012":
        supplemental(files, row, claims)
    print(tag, rev, len(claims), "exact propositions", row["primary_url"])


def exact(tex, old, new):
    require(tex.count(old) == 1, f"Predecessor anchor missing or repeated: {old[:60]}")
    return tex.replace(old, new)


def design(tex, name):
    """Move each title across its unchanged array. Line numbers only select issued source."""
    lines = tex.splitlines(keepends=True)
    if name == "host-parity.tex":
        require(lines[23].startswith(r"\datatitle{tab:host}{Masks"), "012 decimal mask title")
        lines.insert(17, lines.pop(23).replace("{Masks", "{Decimal masks"))
        return "".join(lines)
    require(lines[325].startswith(r"\datatitle{tab:start}") and lines[336].startswith(r"\datatitle{tab:four}"),
            "012 starter and frequency titles")
    lines.pop(336)
    lines.insert(329, r"\datatitle{tab:four}{Four-set counts by multiplicity. Only the orbit counts enter the error \(E\).}" + "\n")
    lines.pop(325)
    lines.insert(317, r"\datatitle{tab:start}{The \(22\) starters in hexadecimal point notation. For example, "
                      r"\texttt{034689} denotes \(\{0,3,4,6,8,9\}\).}" + "\n")
    lines[352:358] = [r"""the four-set returns the four-set. For Theorem~\ref{thm:five}, Lean uses a different
contradiction from the one in Section~2. Let the cycle move points
\(0,\ldots,4\) and fix the other eight. Each four-set
has 36 possible completions to a six-set. Grouping these by the
rotation orbits of the six-sets gives equations that force all 28
six-sets on the fixed points into the family. They then force
more than six blocks through \(\{0,1,5,6\}\).
Relabeling transfers the contradiction to any thirteen-point set.

"""]
    tex = exact("".join(lines), r"\textbf{Table~\thetable.} #2\par}\smallskip}",
                r"\textbf{Table~\thetable.} #2}}")
    tex = exact(tex, "the complement of any five-set in the original design. For cyclic",
                r"""the complement of any five-set in the original design. For Theorem~\ref{thm:hostparity},
\texttt{HostParity.lean} checks parity for each of the two encoded
designs. Of the two parity statements, only the one counting
orbits requires translation invariance. For cyclic""")
    tex = exact(tex, r"""For Tables~\ref{tab:host}--\ref{tab:four}, run
\texttt{check\_host\_parity.py} and \texttt{check\_cyclic.py}
in \texttt{checks/}. Historical""", r"""In \texttt{checks/}, run \texttt{check\_host\_parity.py} for
Table~\ref{tab:host} and \texttt{check\_cyclic.py} for
Tables~\ref{tab:start} and~\ref{tab:four}.
Historical""")
    tex = exact(tex, "directed the investigation.", "directed the research and set the verification standards.")
    return exact(tex, "Separate implementations reproduced the finite checks.",
                 "Separate implementations reproduced the finite checks. "
                 "Gemini Neon reviewed the mathematics and presentation of version~1.0.5.")


def zebra(tex):
    """Only insert the two named titles and references in Theorem 1 and remove punctuation after 55."""
    tex = exact(tex, r"Table~\ref{tab:period} records the resulting period. Table~\ref{tab:small} shows why",
                "The small boards show why")
    titles = (r"\datatitle{tab:period}{First array of Theorem~1. Minimum holes on eight rows for \(n\ge9\).}",
              r"\datatitle{tab:small}{Second array of Theorem~1. Maximum visits at widths 0 through 8.}")
    tex = exact(tex, "\n".join(titles) + "\n", "")
    tex = exact(tex, r"For \(n\ge9\), the number of holes on eight rows is given by",
                r"For \(n\ge9\), Table~\ref{tab:period} gives the number of holes on eight rows. "
                r"Table~\ref{tab:small} gives both maxima through width~8." + "\n" +
                titles[0].replace("First array of Theorem~1. ", ""))
    tex = exact(tex, "The small widths give", titles[1].replace("Second array of Theorem~1. ", ""))
    tex = exact(tex, "34&41&48&55 .", "34&41&48&55")
    tex = exact(tex, "Mark C, D and E, the rows deleted",
                r"At width zero only the empty path is possible. For \(n\ge1\), mark C, D and E, the rows deleted")
    tex = exact(tex, r"The ladder count in Figure~\ref{fig:1} settles the \(8\times15\) question of "
                r"\cite[Fig.~14]{kumar120} and gives 159 visits at width 21.",
                r"The proof files for \cite{six} already certify Kumar's 111 visits on \(8\times15\) "
                r"\cite[Fig.~14]{kumar120} as optimal. The same ladder count as in Figure~\ref{fig:1} "
                r"forces nine holes at width~21, where the insertion in Section~5 gives 159 visits.")
    tex = exact(tex, "gives the maxima, least starting widths, both orientations,",
                "gives all lengths in both orientations, the least starting widths,")
    tex = exact(tex, "the family of distinct sets. Its statements",
                "the family of distinct sets with common ordered endpoints. Its statements")
    tex = exact(tex, "directed the investigation and set the verification requirements.",
                "directed the research and set the verification standards.")
    return exact(tex, "wrote the formalization and drafted the paper.",
                 "wrote the formalization and drafted the paper. Gemini~Neon reviewed version~1.0.3.")


def sources(number, tag, file):
    prior = PREVIOUS[number]
    tex = file("paper/paper.tex", ISSUED).decode()
    before, after = prior.rsplit("-v", 1)[1], tag.rsplit("-v", 1)[1]
    tex = exact(tex, r"\PLversion}{" + before + "}", r"\PLversion}{" + after + "}")
    tex = exact(tex, r"\date{19 December 2026}", r"\date{" + RELEASE_DATE + "}")
    require(tex.count(prior) == (2 if number == "012" else 1), f"{tag} issue links")
    tex = tex.replace(prior, tag)
    tex = design(tex, "paper.tex") if number == "012" else zebra(tex)
    require(file("paper/paper.tex") == tex.encode(), f"{number} article outside exact edits")
    expanded = tex
    for name in AUX[number]:
        source = file("paper/" + name, ISSUED)
        if name == "host-parity.tex":
            source = design(source.decode(), name).encode()
        require(file("paper/" + name) == source, f"{number} included source {name}")
        expanded = exact(expanded, r"\input{" + name.removesuffix(".tex") + "}", source.decode())
    claims = CLAIMS.findall(edition.manuscript_body(expanded))
    require([kind for kind, _ in claims] == ["theorem"] * (4 if number == "012" else 2),
            f"{tag} theorem count")
    return tex, claims


def script(file, tag):
    path = "paper/readback.py"
    prior = PREVIOUS["025"]
    expected = exact(file(path, ISSUED).decode(), prior, tag)
    expected = exact(expected, "19 December 2026", RELEASE_DATE)
    expected = exact(expected, "Version 1.0.3", "Version 1.0.4")
    require(file(path) == expected.encode(), "025 path reader drift")


def reviewed(number, file, preview, guide):
    for group, pins in (("TEXT", TEXT), ("READERS", READERS), ("BUILD", BUILD)):
        for key, expected in pins.items():
            if key[:3] != number:
                continue
            path = key[4:]
            optional = key == "025/GUIDE.md"
            if optional and not guide:
                actual = "ABSENT"
            else:
                data = file(path)
                actual = sha256(data).hexdigest()
                if preview:
                    before = [] if optional else file(path, ISSUED).decode().splitlines(True)
                    print("".join(difflib.unified_diff(before, data.decode().splitlines(True), PREVIOUS[number], key)))
            if preview:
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


def check_bbl(tag, tex, generated):
    citations = re.findall(r"\\cite(?:\[[^\]]*\])?\{([^{}]+)\}", tex)
    keys = {key.strip() for group in citations for key in group.split(",")}
    items = re.findall(r"\\bibitem\{([^{}]+)\}", generated.decode())
    require(generated.count(br"\begin{thebibliography}") == 1
            and generated.rstrip().endswith(br"\end{thebibliography}")
            and keys and sorted(keys) == sorted(items), f"{tag} generated bibliography entries")


# Two probes below each caption. The coordinate and parity checks separately
# cover all the starter words, path words, masks, witnesses and cuts.
ROWS = {
    "012": [
        ("152389135139153165195197", "201269277281291297325393"),
        ("03468901234802367801367904567801457A", "013457012579013458034589"),
        ("physicalfour-sets3963739", "translationorbits3493"),
    ],
    "025": [
        ("nmod6012345", "8n−L8(n)778987"),
        ("L7(n)01131229363948", "L8(n)01131234414855"),
        ("nmod6C,FA,H", "40,3,4,54,5"),
        ("A0C3F1H4A4C1F3H0", "A1C4F2C0A3H1F4C2F0H3"),
        ("7rows,width101112131415", "b786776"),
        ("digit01234567", "column32−2−3−3−223"),
        ("Sevenrows", "4F257214741275"),
    ],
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
                caption = "Table" + k.split(".")[1] + "."
                require(0 <= snippet.find(caption) < snippet.find(first) < snippet.find(last), f"{number} rows below {k}")
                if (number, k) == ("012", "table.2"):
                    starters = (first, "01257801268901235602467A01468A012469",
                                "01478902358A035679013467024567024579", last)
                    require("".join(starters) in snippet, "012 all 22 starters in order")
            heights[k] = y
    return uris, targets, heights


def link_check(number, tag, before, after):
    urls, targets, old = before
    actual, links, new = after
    require(Counter(url.replace(PREVIOUS[number], tag) for url in urls.elements()) == actual,
            f"{tag} changed URL set or multiplicity")
    expected = {k: Counter(hits) for k, hits in targets.items()}
    additions = {"012": [("theorem.1", 5, 1), ("theorem.4", 5, 3), ("table.2", 5, 4)],
                 "025": [("cite.six", 7, 7)]}
    for key, src, dst in additions[number]:
        expected.setdefault(key, Counter())[src, dst] += 1
    require(expected == {k: Counter(hits) for k, hits in links.items()}, f"{tag} missing or moved internal links")
    for k in ((1, 2, 3) if number == "012" else (1, 2)):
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


def witnesses(number, file, work):
    """Replay only the bound incidence checks or the printed path decoder and construction controls."""
    if number == "012":
        support = ["checks/tabu-initial.json", "formal/HostCertificates.lean"]
        programs = ["checks/check_" + key + ".py" for key in
                    ("cyclic", "single_cycle", "five_set_links", "host_parity")]
    else:
        support = ["paths/construct.py", "paths/seven.txt", "paths/eight.txt"]
        programs = ["paths/verify.py", "paths/seven.py", "paths/check_construction.py", "paper/readback.py"]
    for name in support + programs:
        target = work / name
        target.parent.mkdir(parents=True, exist_ok=True)
        target.write_bytes(file(name))
    for name in programs:
        path = work / name
        subprocess.run([sys.executable, "-E", "-s", "-B", path.name], cwd=path.parent, check=True, timeout=120)


def rebuilt_tables(number, raw, rebuilt, work):
    """Recheck the tables after typesetting, allowing different object numbers and line breaks."""
    before, after = (annotations(data, number, True) for data in (raw, rebuilt))
    def table_links(links):
        return {k: Counter(hits) for k, hits in links.items() if k.startswith("table.")}
    require(table_links(before[1]) == table_links(after[1]), f"{number} rebuilt table links")
    if number == "025":
        subprocess.run([sys.executable, "-E", "-s", "-B", "readback.py"], cwd=work, check=True, timeout=120)


def article(number, tag, row, file, build=False, preview=False, guide=False):
    tex, claims = sources(number, tag, file)
    date, = re.findall(r"(?m)^\\date\{(.+?)\}$", tex)
    url = records(number, tag, row, ISSUED, file, date)
    if number == "025":
        script(file, tag)
    reviewed(number, file, preview, guide)
    with TemporaryDirectory() as tmp:
        work = Path(tmp).resolve() / "paper"
        work.mkdir()
        for name in ("paper.tex", *AUX[number], "references.bib"):
            (work / name).write_bytes(file("paper/" + name))
        body = edition.manuscript_body(tex, work)
        require(CLAIMS.findall(body) == claims, f"{tag} statement expansion")
        header = edition.series_source(tex, number, row["version"], tag, work)
        edition.presentation_source(tex, work)
        if not build:
            return
        raw, pages = check_pdf(number, tag, row, file, header, url)
        (work / "paper.pdf").write_bytes(raw)
        witnesses(number, file, work.parent)
        # Start the independent build with sources only.
        (work / "paper.pdf").rename(work.parent / "submitted.pdf")
        engine = "xelatex" if number == "025" else "pdflatex"
        latex = [engine, "-recorder", "-no-shell-escape", "-halt-on-error", "-interaction=nonstopmode", "paper"]
        expected = {work / name for name in ("paper.tex", *AUX[number])}
        bbl = work / "paper.bbl"
        for command in (latex, ["bibtex", "paper"], latex, latex, latex):
            env = dict(os.environ, max_print_line="79") if command[0] == "bibtex" else os.environ
            run = subprocess.run(command, cwd=work, env=env, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
            require(not run.returncode, f"{tag} {run.stdout[-2000:].decode(errors='replace')}")
            if command[0] == "bibtex":
                check_bbl(tag, body, bbl.read_bytes())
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
        rebuilt_tables(number, raw, rebuilt, work)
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
        guide = row["folder"] + "/GUIDE.md" in files
        article(n, tag, row, file, stage == "manuscripts", stage == "inspect", guide)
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
