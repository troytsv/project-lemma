"""Compare the first editorial editions with their direct releases and proof receipts.

Inspect the staged diff before entering any text or script pins. Then run digest
and stage only the printed REVIEWED value. The other fields remain bound.
The digest records a review decision. It cannot assess a mathematical argument.
"""

import argparse
from collections import Counter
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


BASE = "7aa1fc51396142e92c4a9bdb7b799604312ff694"
REVIEWED = "1fd638a3fe9af74d3744206950776adbbc956830fef93228a9df0fc0863a0d16"
BRANCH = "release/review-first-20261228"
GATE = "tools/verify_review.py"
WORKFLOW = ".github/workflows/review-editions.yml"
WORKFLOW_SHA = "e34815e34635c32006bff564acd856393ce4360b0029889c031384cb79966b3d"
SERIES = "editions/series.json"
PAPERS = ("027", "031")
REPO = "https://github.com/troytsv/project-lemma"
# The original releases predate their series entries. Their first publication
# records on main were completed one commit later. Preserve those as well.
DIRECT = {
    "027": dict(slug="cover-23-7-2", pages=7, count=8, run=50755419927,
                revision="c7afe66f5b839cc629d69517b4913500a5d5a0ca",
                receipt="9c9d0f33d529d0c84253d1ed69cea218816e6d3f",
                catalogue="d6ae0a432eb5cd1b1d0cfa0cc5b8aa2000f0b75aaa28c6ca73ecdf655e3d1ef3",
                claims="a5559406e82d91483dd11cd1bfc1eaf197f3332b55a75eda2084aa513fca6473",
                scope="3d6aea769fa13cda8ab09adbc05341b246a04bd9a845d8181ab756867e630afe"),
    "031": dict(slug="fifteen-block-maxima", pages=17, count=25, run=50849605988,
                revision="4c19674e99ab89f8ab1e552411d4d4b59566e154",
                receipt="c880d4ce7598984f3b774e41904c341d07ae4374",
                catalogue="5bcb042ff0ae7249493e0b60e07dc39a5453b47d4990762cd9c74e02d797b9f3",
                claims="2ff319d17f21ce24ab17c93858796b3839d987e6d132a19b9c76955a740faf19",
                scope="0a944581d97a8c85c43ac2628ce5d7598f780c519c2155972b99d8b1265170a2"),
}
EPOCH = {"027": "1798416000", "031": "1798459200"}
TEXT = {
    "027/paper/paper.tex": "8a235c979d21d0e8b4fe1ff836ba94320f387af6a1f8a2010ec5857c5e5b12cb",
    "031/paper/designs.tex": "ed9eda8d5ea8d255397e0290ca848c1dae066c35d229fae85a6b32d806b38bf3",
    "031/paper/endcase.tex": "3e508efadaaafc08440cb7e7fd96be59b4ce401e238868d1a59a79d54661cd96",
    "031/paper/geometry.tex": "6b73d294e8416411fd2d83b2647b32f971cbca003aebe7bf4e7b76b8d9be6434",
    "031/paper/paper.tex": "e34aa23599c4e0c9acf2ac67980652416a65ad508e1a1a293fad071a17f40172",
    "031/paper/quints.tex": "8cd4a41af4ddcea9cdc7492fd911c193bed9a37edd21da8aa0428557cf9bf761",
    "031/paper/ranks.tex": "228385f345845664d607f61cf16ded66c253df1ab06f23a5fbd4d5db5a58457f",
    "031/paper/verification.tex": "aa449a9631677a7e01a7e83e3484f489bf5ba9c94255a665e20cc6d24fce145f",
}
READERS = {
    "027/paper/readback.py": "89eb0d1e2d8bbfbd67fec5f612ec1a4e6e8db9df2db57e30f34310b757477e11",
    "031/paper/readback.py": "c653c1029f311cfd046f66e8deab5220abb7efd0e006b58e1881faa548880984",
}
GUIDES = {
    "027/PUBLICATION.md": "874974cc6d36ed17d066506caf4e367cfe199a5fe9ab054be4163f63f589a894",
    "027/checks/README.md": "9add1a813edd07a3ec138c801f710bc8b2b457ea3ea564e6cd1c0d00a58b3c47",
    "031/PUBLICATION.md": "4d89d0a70a2af08e1bc3d9be4510490bb701ddda452985b4486f1fdb60397598",
    "031/README.md": "d279093fc6e9a66f03403f55ae40afefcf46073690837259ef9acc972f38c260",
    "031/checks/README.md": "427dff7a18c4d97674e3cc2f4df86f985ca550e0f5418eb94428d082203caac4",
}
PDF = {
    "027/paper/paper.pdf": "f750c1d0c20a2581407592ea9ec702be9bb366e93b49b6252a5e0135e27aeb26",
    "031/paper/paper.pdf": "232137428d4b85564e93897c284fa73bb8fdb46654e28465ef1f76be001bc4da",
}
PINS = {"TEXT": TEXT, "READERS": READERS, "GUIDES": GUIDES, "PDF": PDF}
DEPENDENCIES = {"tools/verify_series.py", TOOLS + "check_edition.py", TOOLS + "referee_statements.py",
                TOOLS + "formal_gate.py", TOOLS.removesuffix("scripts/") + "assets/manuscript.tex"}
SHARED = DEPENDENCIES | {".gitattributes", "tools/archive-scope.json", "tools/package_release.py",
                         ".github/workflows/referee-statements.yml", TOOLS + "audit_release.py"}
INPUTS = {"027": [], "031": "points endcase designs geometry prices local ranks quints verification".split()}
PHYSICAL = {
    "027": ["checks/blocks.json", "checks/prices.jsonl"],
    "031": ["checks/designs.py", "checks/quints.py", "checks/originals.json",
            "formal/Grid78.lean", "formal/Other78.lean", "formal/Larger78.lean", "formal/Build15.lean"],
}


def editable(n):
    return {"CITATION.cff"} | {k[4:] for group in PINS.values() for k in group if k.startswith(n + "/")}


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
    for path in DEPENDENCIES:
        require(Path(path).read_bytes().replace(b"\r\n", b"\n") == git("show", rev + ":" + path),
                f"Unstaged dependency: {path}")
    for n in PAPERS:
        d, info = DIRECT[n], catalogue[n]
        commit, slug = d["revision"], d["slug"]
        prior, tag = slug + "-v1.0.0", slug + "-v1.0.1"
        folder = f"problems/{n}-{slug}/"
        require(git("rev-parse", "--verify", f"refs/tags/{prior}^{{commit}}").decode().strip() == commit,
                f"{prior} moved")
        require(git("show", "-s", "--format=%P", d["receipt"]).decode().strip() == commit,
                f"{prior} wrong publication record")
        require(fingerprint(info) == d["catalogue"] and info["tag"] == prior
                and info["release_commit"] == info["proof_revision"] == commit
                and info["verification"] == f"{REPO}/actions/runs/{d['run']}/attempts/1"
                and info["statement"] == f"{REPO}/blob/{commit}/{folder}Statement.lean"
                and info["proof"] == f"{REPO}/tree/{prior}/{folder}formal", f"{prior} catalogue mismatch")
        for previous in (read(commit, SERIES), old):
            require(not any(k.startswith(slug + "-v") or str(row["number"]).zfill(3) == n for k, row in previous.items()),
                    f"{prior} expected a direct release")
        issued = tree(commit)
        paths = {p for p in issued if p.startswith(folder)}
        pub = folder + "PUBLICATION.md"
        for source in (tree(BASE), files):
            require(paths == {p for p in source if p.startswith(folder)}
                    and all(source[p][:7] == issued[p][:7] == "100644:" for p in paths),
                    f"{tag} problem inventory or mode")
        require({p for p in paths if tree(BASE)[p] != issued[p]} == {pub}
                and tree(BASE)[pub] == tree(d["receipt"])[pub], f"{prior} predecessor history")
        delta = {folder + k for k in editable(n)}
        require(delta == paths & changes.keys(), f"{tag} unexpected problem edits")
        allowed.update(delta)
        pdf = folder + "paper/paper.pdf"
        require(sha256(git("show", commit + ":" + pdf)).hexdigest() == info["pdf_sha256"],
                f"{prior} issued PDF")
        inventory = folder + "formal/theorem-contracts.json"
        row = dict(number=n, predecessor=prior, folder=folder[:-1], version="1.0.1", pages=d["pages"],
                   title=info["title"], pdf_sha256=sha256(git("show", rev + ":" + pdf)).hexdigest(),
                   inventory=inventory, inventory_sha256=sha256(git("show", commit + ":" + inventory)).hexdigest(),
                   proof_revision=commit, contracts=d["count"], primary_url=info["verification"],
                   proof_url=f"{REPO}/tree/{commit}/{folder}formal")
        old[tag] = row
        yield n, tag, row
    require(fingerprint(new) == fingerprint(old), "Series history, scope or proof reference changed")
    require(not changes.keys() - allowed, f"Unexpected edits: {sorted(changes.keys() - allowed)}")


def proof(number, tag, row, files, file):
    folder = row["folder"] + "/"
    rev = row["proof_revision"]
    d = DIRECT[number]

    def inputs(objects):
        chosen = selected(objects, number, row)
        chosen.update((p, objects[p]) for p in SHARED)
        chosen.update((p, value) for p, value in objects.items()
                      if p.startswith(folder) and p[len(folder):] not in editable(number))
        return chosen

    original = inputs(tree(rev))
    require(fingerprint(original) == d["scope"], f"{tag} original proof scope")
    require(inputs(files) == inputs(tree(BASE)) == original, f"{tag} proof input drift")
    raw = file("formal/theorem-contracts.json")
    require(sha256(raw).hexdigest() == row["inventory_sha256"], f"{tag} inventory digest")
    with TemporaryDirectory() as tmp:
        problem = Path(tmp) / row["folder"]
        (problem / "formal").mkdir(parents=True)
        (problem / "formal/theorem-contracts.json").write_bytes(raw)
        (problem / "Statement.lean").write_bytes(file("Statement.lean"))
        _, _, claims = check_statement(problem)
    require(claims == json.loads(raw, object_pairs_hook=unique)["claims"] and fingerprint(claims) == d["claims"]
            and len(claims) == len({c["theorem"] for c in claims}) == len({c["id"] for c in claims})
            == row["contracts"], f"{tag} statement list")
    print(tag, rev, len(original), "protected inputs,", len(claims), "exact propositions", row["primary_url"])


def once(s, old, new):
    require(s.count(old) == 1, f"Expected one occurrence of {old!r}")
    return s.replace(old, new)


def revision(n, path, text, prior, tag):
    """Generate the permitted bytes from the original, including every input file."""
    s = text.replace(prior, tag)
    if path == "CITATION.cff":
        s = once(s, 'date-released: "2026-12-21"', 'date-released: "2026-12-28"')
        return s.replace('version: "1.0.0"', 'version: "1.0.1"')
    if path == "paper/readback.py":
        # In particular, the older work cited by 031 retains its own tag.
        return once(once(s, "21 December 2026", "28 December 2026"), "Version 1.0.0", "Version 1.0.1")
    if path == "paper/paper.tex":
        s = once(s, r"\PLversion}{1.0.0}", r"\PLversion}{1.0.1}")
        s = once(s, r"\date{21 December 2026}", r"\date{28 December 2026}")
        top = {"027": r"""% Land before the data. Keep the decoding notes immediately below each display.
\newenvironment{linkeddisplay}[2]{\begin{center}\refstepcounter{#1}\label{#2}}{\end{center}}""",
               "031": r"""% Place each PDF destination at the top of its table, including after a page break.
\newcommand{\tabtarget}[1]{\noalign{\refstepcounter{table}\label{#1}}}"""}[n]
        s = once(s, r"\newcommand{\tabcap}", top + "\n" + r"\newcommand{\tabcap}")
        for short, kind in (("tab", "table"), ("fig", "figure")):
            cap = "\\newcommand{\\" + short + "cap}"
            s = once(s, cap + "[2]", cap + "[1]")
            s = once(s, r"\noindent\refstepcounter{" + kind + r"}\label{#1}", r"\noindent")
            s = once(s, "\\the" + kind + ".} #2", "\\the" + kind + ".} #1")
    if (n, path) in {("027", "paper/paper.tex"), ("031", "paper/verification.tex")}:
        last = "and drafted the " + ("paper." if n == "027" else "manuscript.")
        s = once(s, last, last + " Gemini Neon reviewed the mathematics and presentation of version 1.0.0.")
    if n == "027":
        for label in ("tab:blocks", "tab:width", "tab:calls", "fig:pair", "tab:miss"):
            kind = "table" if label.startswith("tab:") else "figure"
            start = "\n" + r"\begin{center}"
            require(start in s, "Missing centered display")
            s = s.replace(start, "\n" + r"\begin{linkeddisplay}{" + kind + "}{" + label + "}", 1)
            cap = "\n\\" + label[:3] + "cap"
            s = once(s, r"\end{center}" + cap + "{" + label + "}", r"\end{linkeddisplay}" + cap)
        return s
    if path == "paper/geometry.tex":
        s = once(s,
                 r"If a direction contributes weight \(q\) to \(T\), its three lines together carry at least "
                 r"\(3q+A_4\). Thus \(3q\le18k-5W<4W-12k\le T\). All four directions must occur in \(T\).",
                 r"Let a direction contribute \(q>0\) to \(T\). Every row meets a type counted in \(q\) on one "
                 r"of the three lines. Hence \(3q+A_4\le3k\), so \(3q\le18k-5W<4W-12k\le T\). Since the "
                 r"contributions sum to \(T\), all four directions occur.")
    if path == "paper/endcase.tex":
        picture = r"\begin{picture}(370,86)"
        s = once(s, picture, picture + "\n" + r"\put(0,82){\refstepcounter{figure}\label{tip}}")
        s = once(s, r"\figcap{tip}", r"\figcap")
    if path == "paper/quints.tex":
        box = r"\noindent\begin{minipage}{\linewidth}"
        s = once(s, box, r"\smallskip" + box)
        s = once(s, r"\tabcap{graphs}", r"\setlength{\smallskipamount}{0pt}% Use this gap above the table instead."
                 + "\n" + r"\tabcap{graphs}")
    keys = re.findall(r"\\tabcap\{([a-z]+)\}", s)
    if keys:
        tables = re.finditer(r"\\begin\{tabular\}[^\n]*\n", s)
        for m, label in reversed(list(zip(tables, keys, strict=True))):
            s = s[:m.end()] + r"\tabtarget{" + label + "}\n" + s[m.end():]
            s = once(s, r"\tabcap{" + label + "}", r"\tabcap")
    return s


def publication(n, row, file):
    record = file("PUBLICATION.md").decode()
    heading, _, history = file("PUBLICATION.md", BASE).decode().partition("\n\n")
    start = heading + "\n\n## Version 1.0.1 · 28 December 2026\n\n"
    added = record[len(start):-len(history)]
    require(history and record.startswith(start) and record.endswith("\n\n" + history)
            and "\n## Version " not in added and "](" + edition.RELEASES + row["predecessor"] + ")" in added,
            f"{n} completed publication record")
    require("SOURCE_DATE_EPOCH=" + EPOCH[n] in file("checks/README.md").decode(), f"{n} build date")
    for path in ("README.md", "checks/README.md"):
        def links(at):
            return Counter(re.findall(rb"\]\(([^)\n]+)\)", at))
        require(links(file(path, BASE)) <= links(file(path)), f"{n} missing guide references in {path}")


def reviewed(n, tag, row, file, preview):
    paths = ["CITATION.cff", "paper/readback.py", "paper/paper.tex"]
    paths.extend(f"paper/{name}.tex" for name in INPUTS[n])
    for path in paths:
        expected = revision(n, path, file(path, row["proof_revision"]).decode(), row["predecessor"], tag)
        require(file(path) == expected.encode(), f"{n} unexpected change in {path}")
    publication(n, row, file)
    for group, pins in PINS.items():
        for key, expected in pins.items():
            if not key.startswith(n + "/"):
                continue
            path = key[4:]
            data = file(path)
            actual = sha256(data).hexdigest()
            if preview:
                if group != "PDF":
                    old = file(path, BASE).decode().splitlines(True)
                    print("".join(difflib.unified_diff(old, data.decode().splitlines(True), "base/" + key, key)))
                print(group, key, actual)
            else:
                require(actual == expected, f"Unreviewed {group} {key}")


# The source pages include repeated references. Each probe is a unique
# header, data row or figure label in the corresponding printed PDF.
MARKS = {
    "027": {
        "table.1": (2, [2], 72, 633.43, "22 points 23 points", "1 1 2 3 6 15 21 22 1 2", "16 8 10 11 14 18 20 21"),
        "table.2": (3, [3, 6], 72, 248.20, "n 0 1 2 3 4 5 6 7 8 9", "Layouts 1 1 3 11 36 141"),
        "table.3": (4, [4, 6], 72, 324.49, "Layouts Candidates Calls Accepted layouts",
                    "10 459 4975 35318 0", "Total 568 10185 47226 0"),
        "table.4": (6, [6], 72, 633.43, "Low columns, then high rows", "10 1 2 16 32 63 68 136",
                    "1259d 1259d 126ab 01278c"),
        "figure.1": (5, [5, 6], 72, 464.18, "j 0 1 2 3 4 5 6 7 8 9 10"),
    },
    "031": {
        "table.1": (1, [4], 150.87, 269.70, "k 2 3 4 5 6", "6 9 13 16 19 22 26", "53 56 60 64 67"),
        "table.2": (5, [5, 5], 114.61, 670.34, "BXZ BXY CXZ DXY", "General x", "6 8 0 4 4 8 8 0"),
        "table.3": (6, [5], 166.20, 723.60, "19 points,", "01234 1 01234 3 0567 5", "358BD"),
        "table.4": (12, [12], 118.31, 636.38, "initial D bound", "9 108 18", "too little weight"),
        "table.5": (15, [15, 16, 17], 170.03, 202.74, "Edges Initial", "ab, ab, ab 21 0", "Total 147 21 10 4 0"),
        "figure.1": (3, [4], 121.69, 214.67, "Full class A"),
    },
}


def visible(text, probe, left, top):
    search = text.search(probe, match_case=True, consecutive=True)
    hit = search.get_next()
    require(hit and not search.get_next() and text.get_text_range(*hit) == probe, f"Ambiguous mark {probe!r}")
    boxes = [text.get_charbox(hit[0] + i) for i, c in enumerate(probe) if not c.isspace()]
    lo = min(box[1] for box in boxes)
    hi = max(box[3] for box in boxes)
    require(0 < lo < hi < top and 1 < hi-lo < 24 and min(box[0] for box in boxes) >= left,
            f"Clipped or out-of-order mark {probe!r}")
    return lo


def navigation(raw, n, check_positions):
    import pypdf
    import pypdfium2 as pdf

    doc = pypdf.PdfReader(io.BytesIO(raw), strict=True)
    names, targets, uris, boxes = doc.named_destinations, [], [], []
    pages = {k: doc.get_destination_page_number(d) + 1 for k, d in names.items()}
    require(all(1 <= p <= len(doc.pages) for p in pages.values()), f"{n} invalid named destination")
    for i, page in enumerate(doc.pages, 1):
        for ref in page.get("/Annots", []):
            action = ref.get_object()["/A"]
            if action["/S"] == "/URI":
                uris.append((i, str(action["/URI"])))
            else:
                key = action["/D"]
                require(action["/S"] == "/GoTo" and key in names, f"{n} broken destination {key}")
                targets.append((i, str(key), pages[key]))
                if str(key).startswith(("table.", "figure.")):
                    boxes.append((i, str(key), list(map(float, ref.get_object()["/Rect"]))))
    require({u for _, u in uris} == edition.pdf_uris(raw), f"{n} URI reader disagreement")
    marked = Counter((i, key, p) for key, (p, sources, *_) in MARKS[n].items() for i in sources)
    require(Counter(x for x in targets if x[1].startswith(("table.", "figure."))) == marked,
            f"{n} table or figure references")
    if check_positions:
        with pdf.PdfDocument(raw) as view:
            # Include a glyph when its centre is in the clickable area. An
            # overlap test alone also picks up descenders from the previous line.
            for i, key, (x, y, right, top) in boxes:
                page = view[i-1]
                text = page.get_textpage()
                label = []
                for j in range(text.count_chars()):
                    a, b, c, d = text.get_charbox(j)
                    if x < (a+c)/2 < right and y < (b+d)/2 < top:
                        label.append(text.get_text_range(j, 1))
                require("".join(label).strip() == key.split(".")[1], f"{n} printed link to {key} on page {i}")
            for key, (p, _, x, y, *probes) in MARKS[n].items():
                dest = names[key]
                require(dest.typ == "/XYZ" and abs(float(dest.left)-x) < .1 and abs(float(dest.top)-y) < .1,
                        f"{n} wrong destination for {key}")
                page = view[p-1]
                text = page.get_textpage()
                top = float(dest.top)
                for probe in probes:
                    top = visible(text, probe, float(dest.left), top)
    return targets, uris


def committed(n, tag, row, file, header):
    raw = file("paper/paper.pdf")
    previous = file("paper/paper.pdf", row["proof_revision"])
    before, urls = navigation(previous, n, False)
    after, links = navigation(raw, n, True)
    require(before == after and [(i, url.replace(row["predecessor"], tag)) for i, url in urls]
            == links, f"{tag} links moved or changed")
    url = edition.release_url(tag, row["version"])
    pages, metadata = edition.extract(raw)
    issues = (edition.inspect(pages, metadata, row["version"]) + edition.series_pdf(raw, header)
              + edition.presentation_pdf(pages, url) + edition.compact_pdf(pages, edition.pdf_uris(raw), url))
    require(len(pages) == row["pages"] and metadata["Title"] == row["title"] and not issues,
            f"{tag} title, page count or layout: {issues}")
    print(tag, row["pdf_sha256"], len(after), "internal links,", len(links), "external")
    return raw


def reader(n, file, work):
    # Execute only the checked script and its immutable local inputs in isolation.
    script = work / "paper/readback.py"
    for name in ("CITATION.cff", "paper/readback.py", "paper/paper.pdf", *PHYSICAL[n]):
        path = work / name
        path.parent.mkdir(exist_ok=True, parents=True)
        path.write_bytes(file(name))
    subprocess.run([sys.executable, "-I", "-B", str(script)], cwd=work, check=True)


def recorder(work, expected, tag):
    lines = (work / "paper.fls").read_text(encoding="utf-8").splitlines()
    used = {(work / line[6:]).resolve() for line in lines
            if line.startswith("INPUT ") and line.lower().endswith((".tex", ".bbl", ".bib"))}
    packages = (Path("/usr/share/texlive/texmf-dist"), Path("/usr/share/texmf"))
    local = {p for p in used if p.suffix != ".tex" or not any(p.is_relative_to(root) for root in packages)}
    require(local == expected, f"{tag} unexpected TeX inputs: {local ^ expected}")


def bibliography(body, generated, tag):
    citations = re.findall(r"\\cite(?:\[[^\]]*\])?\{([^{}]+)\}", body)
    keys = {key.strip() for group in citations for key in group.split(",")}
    items = re.findall(r"\\bibitem\{([^{}]+)\}", generated.decode())
    require(generated.count(br"\begin{thebibliography}") == 1 and generated.rstrip().endswith(br"\end{thebibliography}")
            and keys and sorted(keys) == sorted(items), f"{tag} generated bibliography entries")


def rebuild(n, tag, row, raw, work, body, expected):
    env = dict(os.environ, SOURCE_DATE_EPOCH=EPOCH[n], FORCE_SOURCE_DATE="1", TZ="UTC")
    latex = ["xelatex", "-recorder", "-no-shell-escape", "-halt-on-error", "-interaction=nonstopmode", "paper.tex"]
    for command in (latex, ["bibtex", "paper"], latex, latex):
        run = subprocess.run(command, cwd=work, env=env, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
        require(not run.returncode, f"{tag} {run.stdout[-2000:].decode(errors='replace')}")
        if command[0] == "bibtex":
            bbl = work / "paper.bbl"
            bibliography(body, bbl.read_bytes(), tag)
            expected.add(bbl)
        else:
            recorder(work, expected, tag)
    build_output(work, tag, row, raw)
    print(tag, "XeLaTeX and bibliography rebuilt separately")


def build_output(work, tag, row, raw):
    log = (work / "paper.log").read_text(errors="replace")
    blg = (work / "paper.blg").read_text(errors="replace")
    errors = re.findall(r"(?im)^.*(?:overfull \\[hv]box|undefined (?:references|citations)|missing character|"
                        r"(?:Citation|Reference) .* undefined|labels may have changed).*$", log)
    errors.extend(re.findall(r"(?im)^.*(?:Warning--|error message).*$", blg))
    rebuilt = (work / "paper.pdf").read_bytes()
    require(not errors and edition.pdf_uris(rebuilt) == edition.pdf_uris(raw), f"{tag} rebuild or URLs: {errors}")
    pages, metadata = edition.extract(rebuilt)
    require(len(pages) == row["pages"] and metadata["Title"] == row["title"]
            and all(row["version"] in p for p in pages), f"{tag} rebuilt pages or metadata")


def article(n, tag, row, file, build=False, preview=False):
    reviewed(n, tag, row, file, preview)
    with TemporaryDirectory() as tmp:
        work = Path(tmp).resolve()
        inputs = [name + ".tex" for name in ["paper", *INPUTS[n]]]
        for name in [*inputs, "references.bib"]:
            (work / name).write_bytes(file("paper/" + name))
        tex = file("paper/paper.tex").decode()
        require(re.findall(r"\\input\{([^{}]+)\}", tex) == INPUTS[n], f"{tag} manuscript components")
        header = edition.series_source(tex, n, row["version"], tag, work)
        edition.presentation_source(tex, work)
        body = edition.manuscript_body(tex, work)
        if build:
            raw = committed(n, tag, row, file, header)
            with TemporaryDirectory() as root:
                reader(n, file, Path(root))
            rebuild(n, tag, row, raw, work, body, {work / name for name in inputs})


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
