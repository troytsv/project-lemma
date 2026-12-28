"""Compare the editorial editions of Papers 030 and 032 with their direct releases and proof receipts.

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


BASE = "16bb87480f0cba43dd8313f9acdbe3552ccab4e2"
REVIEWED = "22929a1a9eecb1cf971fa681849394b8285af1239a1fd69526473f383b775016"
BRANCH = "release/review-final-20261228"
GATE = "tools/verify_review.py"
WORKFLOW = ".github/workflows/review-editions.yml"
WORKFLOW_SHA = "919a138819cade1c5833203ddadd2ab11ff01e3e0f6f13f73a41da1f11743154"
SERIES = "editions/series.json"
PAPERS = ("030", "032")
REPO = "https://github.com/troytsv/project-lemma"
# The original releases predate their series entries. Their first publication
# records on main were completed one commit later. Preserve those as well.
DIRECT = {
    "030": {
        "catalogue": "387977cddf92771a4cc38d8fe1f24819c460ff60a47a39ecf1385c6460bf68e3",
        "claims": "cbc9dc2aad13dd27c6d9d23c58f195282107573b7ce1f652bc2b13cb45c5310d",
        "count": 29,
        "history": "23a059e2cf039625adedc40f30c9ed5303781931201be04b4a081d413073b1f7",
        "job": 156917504401,
        "old_pdf": "32ff8edd6d331a937ba659a8ba1d805d06871d7e4104d4a68e70d52dc91b5d60",
        "pages": 10,
        "receipt": "607d97af9ac04ad31b43bc11330df50378718a4f",
        "revision": "6e3977e9ad084b50800246c9a60ae8326c55e350",
        "run": 50841940741,
        "scope": "487e6851990e2cc1e6b9e013c333c5d8fb6575e0b6a493d218a0f9f6c21dc52f",
        "slug": "lost-diagonal-sums",
        "zip": "fff2fdd9d2a5c1b7b41fe24c51e1a599e408a75e7e5dfcea8e77a62882a2a599"
    },
    "032": {
        "catalogue": "9cd8f37a5217468510f9936f98fbaf5af7e7284fa08df8952fa1ea30b2e83a25",
        "claims": "d5441bcbd43b494d1836774352e19341b2796883786c8add5762f9952563a8cc",
        "count": 38,
        "history": "e76e95ae656ea45ff65af05be6b6d76b160dca8ae1baa2de9d8a32fb3b980af0",
        "job": 157113872222,
        "old_pdf": "50141f3a81336d8305e2d330205b3d724cd8d71c513d6701507299d06636e6d6",
        "pages": 17,
        "receipt": "91e72f2f3b1909bb1293c963d7f0a2e7e64cdfff",
        "revision": "8a49632481335685a95948568a1c5914ffa797fd",
        "run": 50898535321,
        "scope": "5235d08beab5cae2d205b21e317d2a129a923dfdc6dec560348f27874ae25095",
        "slug": "nut-graphs-order-17n",
        "zip": "bf61b3f2922549e28d463252715aa6609299324e953444b525c92b37e680e936"
    }
}
EPOCH = {"030": "1797811200", "032": "1798459200"}
TEXT = {
    "030/paper/paper.tex": "6853023932d0beb6ebda7210fe262ffbee02526a6ce9d740ce9d96ba0df5fb29",
    "032/paper/paper.tex": "54dc4f17cf5c315e527acc9c4c8b2d397fec41e9f18d0c1fa70e8872a1dd5852"
}
READERS = {
    "030/paper/readback.py": "34f815f057f3e815468bcff0b283d4221bf8bb4211bc9f18a5ec6b8612eb7447",
    "032/paper/readback.py": "bab17ae1d43ff3025dead0ffbe8f71dbfa44a21469251c893ad15a754f7d6e97"
}
GUIDES = {
    "030/PUBLICATION.md": "f1d304e1bb5ae1c9688bfe65ad30e88c5be83ae0369c4b75ca2bc0caf8473599",
    "032/PUBLICATION.md": "e12714788178aee3a49bf7055df2687fff13a88824f03884289b37c286b1399d",
    "032/README.md": "7e454e77c7c090d0e13ff50f723b96956ee28d4b6eda414b7264b387af7ab110",
    "032/checks/README.md": "d9c2e71e8c93919bc1009f50a8363d9d931c542f1d0d9ad43c7f7f9b13bf03de"
}
PDF = {
    "030/paper/paper.pdf": "fe94add6f0aabacf352c3545c7803da517863070f887e8016f2afb3a12a00dbb",
    "032/paper/paper.pdf": "63202501f846e2924df15617877f24ecb58bff817bb5b9333536b398200de2da"
}
PINS = {"TEXT": TEXT, "READERS": READERS, "GUIDES": GUIDES, "PDF": PDF}
DEPENDENCIES = {"tools/verify_series.py", TOOLS + "check_edition.py", TOOLS + "referee_statements.py",
                TOOLS + "formal_gate.py", TOOLS.removesuffix("scripts/") + "assets/manuscript.tex"}
SHARED = DEPENDENCIES | {".gitattributes", "tools/archive-scope.json", "tools/package_release.py",
                         ".github/workflows/referee-statements.yml", TOOLS + "audit_release.py"}
INPUTS = {"030": [], "032": []}
PHYSICAL = {
    "030": ["checks/physical.py", "checks/windows.py", "formal/ShortWindows.lean", "formal/SixWindows.lean"],
    "032": ["checks/verify.py", "formal/NutOrderThree.lean"],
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


def indexes(rev, changes):
    """Both landing tables keep every claim and all other papers. Only the version links move."""
    tables = {"README.md", "problems/README.md"}
    journal = "editions/README.md"
    if not changes.keys() & (tables | {journal}):
        return
    require(tables | {journal} <= changes.keys(), "Incomplete index updates")
    for path in sorted(tables):
        old = git("show", BASE + ":" + path).decode()
        for n in PAPERS:
            prior = DIRECT[n]["slug"] + "-v1.0.0"
            rows = [line for line in old.splitlines() if line.startswith(f"| [{n} · ")]
            require(len(rows) == 1 and rows[0].count(prior) == 2
                    and rows[0].count("v1.0.0") == 3, f"{n} landing row")
            old = once(old, rows[0], rows[0].replace("v1.0.0", "v1.0.1"))
        require(old.encode() == git("show", rev + ":" + path), f"Unrelated index edit in {path}")
    header = "## 28 December 2026\n\n"
    before = git("show", BASE + ":" + journal).decode()
    after = git("show", rev + ":" + journal).decode()
    prefix, sep, history = before.partition(header)
    require(sep and history and after.startswith(prefix + sep) and after.endswith(history), "Edition log history")
    extra = after[len(prefix + sep):-len(history)]
    for n in PAPERS:
        d = DIRECT[n]
        title = f"**[Paper {n} v1.0.1]({REPO}/releases/tag/{d['slug']}-v1.0.1)**"
        proof = f"[Earlier proof check]({REPO}/actions/runs/{d['run']}/attempts/1)"
        lead, _, extra = extra.partition("\n\n")
        prose, _, extra = extra.partition("\n\n")
        require(lead == title + " · " + proof and re.fullmatch(r"[^#<>\[\]*\r\n]{12,500}", prose),
                f"{n} edition log links or description")
    require(not extra, "Unexpected edition entry")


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
        path = f"docs/verification/receipts/{prior}.json"
        record = read(BASE, path)
        require(files[path] == tree(BASE)[path]
                and sha256(git("show", BASE + ":" + path)).hexdigest() == d["history"]
                and record["proof_revision"] == record["release_commit"] == commit and record["tag"] == prior
                and record["archive"]["sha256"] == d["zip"] and record["evidence"]["control_count"] == d["count"]
                and record["pdf_sha256"] == d["old_pdf"] == info["pdf_sha256"]
                and record["hosted"]["run_id"] == d["run"] and record["hosted"]["attempt"] == 1,
                f"{prior} previous public evidence")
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
        require(str(d["job"]).encode() in git("show", BASE + ":" + pub), f"{prior} previous proof job")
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
    indexes(rev, changes)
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
    """Generate all permitted changes to the article and citation from the proof tag."""
    s = text.replace(prior, tag)
    if path == "CITATION.cff":
        s = once(s, 'date-released: "2026-12-21"', 'date-released: "2026-12-28"')
        return s.replace('version: "1.0.0"', 'version: "1.0.1"')
    if path == "paper/readback.py" and n == "030":
        s = once(s, "ProjectLemma03021December2026·Version1.0.0", "ProjectLemma03028December2026·Version1.0.1")
        return once(s, 'ran the checks and drafted the paper.")',
                    'ran the checks and drafted the paper. "\n'
                    '        "Gemini Neon reviewed the mathematics and presentation of version 1.0.0.")')
    require(path == "paper/paper.tex", "Unexpected source")
    s = once(s, r"\PLversion}{1.0.0}", r"\PLversion}{1.0.1}")
    s = once(s, r"\date{21 December 2026}", r"\date{28 December 2026}")
    if n == "030":
        s = once(s, r"""{Visonà's A341584}
(fix \(0,1\) and try each larger residue in order).""", r"""{Visonà's A341584}.
To check these values, normalize two points to \(0,1\) by an affine map.
Starting with \(\{0,1\}\), try each larger residue in order.
If it creates no progression modulo \(p\), add it, recurse, then remove it.
Record the largest size reached. For instance, modulo \(17\) the set
\(\{0,1,3,4\}\) admits no extension, but replacing \(4\) by \(7\)
allows \(8\).
""")
        return once(s, "drafted the paper.", "drafted the paper.\n"
                    "Gemini Neon reviewed the mathematics and presentation of version~1.0.0.")
    # Move the complete caption lines, preserving the six data arrays verbatim.
    lines = s.splitlines(keepends=True)
    lines[57] = once(lines[57], r" #2\par}\medskip", r" #2}\nobreak")
    for start, title in [(97, 103), (171, 179), (270, 282), (286, 293), (394, 402)]:
        caption = lines.pop(title-1)
        require(caption.startswith(r"\tabcap{tab:"), "Expected a complete caption")
        lines.insert(start-1, caption)
    title, argument = lines[633].split("} Dirichlet", 1)
    lines[625:634] = [r"The five residues in Table~\ref{tab:progressions} " + lines[632],
                      title + "}\n", *lines[626:632], "Dirichlet" + argument]
    s = once("".join(lines), "adjacent in $H$, put", "adjacent in~$H$,~put")
    s = once(s, "using $My=-Ax$ gives", r"using \mbox{$My=-Ax$}~gives")
    s = once(s, r"\qbezier(282.00,16.19)(358,37)(434.28,57.89)",
             r"""\qbezier(282.00,16.19)(338,31.525)(394,46.86)
\qbezier(394,46.86)(400,48.50)(414,49.50)
\qbezier(414,49.50)(428,50.50)(434.28,57.89)""")
    return once(s, "drafted the paper.", "drafted the paper. Gemini~Neon reviewed version~1.0.0.")


def publication(n, row, file):
    record = file("PUBLICATION.md").decode()
    heading, _, history = file("PUBLICATION.md", BASE).decode().partition("\n\n")
    start = heading + "\n\n## Version 1.0.1 · 28 December 2026\n\n"
    added = record[len(start):-len(history)]
    require(history and record.startswith(start) and record.endswith("\n\n" + history)
            and "\n## Version " not in added and "](" + edition.RELEASES + row["predecessor"] + ")" in added,
            f"{n} completed publication record")
    build_guide = "formal/README.md" if n == "030" else "checks/README.md"
    require("SOURCE_DATE_EPOCH=" + EPOCH[n] in file(build_guide).decode(), f"{n} build date")
    for path in ("README.md", build_guide):
        def links(at):
            return Counter(re.findall(rb"\]\(([^)\n]+)\)", at))
        require(links(file(path, BASE)) <= links(file(path)), f"{n} missing guide references in {path}")


def reviewed(n, tag, row, file, preview):
    paths = ["CITATION.cff", "paper/readback.py", "paper/paper.tex"]
    if n == "032":
        # This reader also checks the six relocated tables and the altered strokes in Figure 1.
        # Its complete byte string is restricted independently of the review decision below.
        paths.remove("paper/readback.py")
        require(sha256(file("paper/readback.py")).hexdigest() ==
                "bab17ae1d43ff3025dead0ffbe8f71dbfa44a21469251c893ad15a754f7d6e97", "032 unexpected reader")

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


# Page, pages with references (including repeats), target coordinates, then
# ordered probes for the caption and the top and bottom of each data array.
MARKS = {
    "030": {
        "figure.1": (3, [3], 72, 553.99, "Figure1.Thefouredges", "modulo19."),
        "table.1": (4, [4], 72, 355.89, "Table1.Weights", "nqw(i)v(i)", "5i−3[i=4]6[i=4]10i"),
        "table.2": (6, [6], 72, 649.74, "Table2.Candidates", "pDcandidatestriples", "41H(1)5,9,10,32,33,3720"),
        "table.3": (6, [6, 6, 6], 72, 260.62, "Table3.Eachrow", "RowAdditionalpoints", "193210(19,12)"),
        "table.4": (7, [1, 7, 8], 72, 273.52, "Table4.Allexcesses", "37{0,1,3}43", "413Q1366or7"),
    },
    "032": {
        "figure.1": (5, [5], 72.04, 199.78, "Figure1.Foroneadjacent", "indicesmoduloseven."),
        "table.1": (1, [1], 72, 190.73, "Table1.Readeach", "condition3", "18202426"),
        "table.2": (4, [4], 72, 537.88, "Table2.Theleft", "qRHmtrs", "13Q2K213441826"),
        "table.3": (6, [6], 72, 635.43, "Table3.Mixedoffsets", "102012210120", "2754,1558)"),
        "table.4": (6, [6], 72, 438.39, "Table4.Twomotions", "(0,2,3,1,4)", "4,5,2,9,3,6)"),
        "table.5": (9, [9], 72, 303.91, "Table5.Restrictions", "(m,t)necessary", "(8,9)s=6"),
        "table.6": (16, [16], 72, 619.39, "Table6.Oneprogression", "pmod5460", "18202426∞"),
    },
}


def visible(text, left, top, probes):
    from unicodedata import normalize
    printed = text.get_text_bounded(left-2, max(0, top-224), 612, top+2)
    remaining = "".join(normalize("NFKC", printed).split())
    for probe in probes:
        _, hit, remaining = remaining.partition(probe)
        require(hit, f"Clipped or out-of-order mark {probe!r}")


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
                text.close()
                page.close()
            for key, (p, _, x, y, *probes) in MARKS[n].items():
                dest = names[key]
                require(dest.typ == "/XYZ" and abs(float(dest.left)-x) < .1 and abs(float(dest.top)-y) < .1,
                        f"{n} wrong destination for {key}")
                page = view[p-1]
                text = page.get_textpage()
                visible(text, float(dest.left), float(dest.top), probes)
                text.close()
                page.close()
    return targets, uris


def expected_links(n, prior, tag, targets, urls):
    """Only 032 changes anchor naming or the page of one bibliography entry."""
    renamed = {}
    moved = set()
    if n == "032":
        renamed = {f"equation.{section}.{i}": f"equation.{i}"
                   for i, section in enumerate((1, 1, 1, 1, 2, 3, 4, 5, 6, 6, 6, 7), 1)}
        for kind, ids in (("definition", [1]), ("example", [4, 6]), ("lemma", [5, 7, 8, 9, 12, 13, 15]),
                          ("corollary", [11, 14])):
            renamed.update({f"theorem.{i}": f"{kind}.{i}" for i in ids})
        moved = {"https://doi.org/10.1007/s00013-005-1421-z", "https://arxiv.org/abs/math/0310200v1"}
    inside = [(i, renamed.get(key, key), 16 if n == "032" and (i, key, p) == (7, "cite.mueller", 17) else p)
              for i, key, p in targets]
    outside = [(16 if i == 17 and url in moved else i, url.replace(prior, tag)) for i, url in urls]
    return inside, outside


def committed(n, tag, row, file, header):
    raw = file("paper/paper.pdf")
    previous = file("paper/paper.pdf", row["proof_revision"])
    before, urls = navigation(previous, n, False)
    after, links = navigation(raw, n, True)
    require(expected_links(n, row["predecessor"], tag, before, urls) == (after, links),
            f"{tag} links moved or changed")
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
    for target in [script, *[work / k for k in PHYSICAL[n] if k.endswith(".py")]]:
        subprocess.run([sys.executable, "-I", "-B", str(target)], cwd=work, check=True, timeout=150)


def recorder(work, expected, tag):
    lines = (work / "paper.fls").read_text(encoding="utf-8").splitlines()
    used = {(work / line[6:]).resolve() for line in lines
            if line.startswith("INPUT ") and line.lower().endswith((".tex", ".bbl", ".bib"))}
    packages = (Path("/usr/share/texlive/texmf-dist").resolve(), Path("/usr/share/texmf").resolve())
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


def rebuilt_tables(raw, n):
    """Independent typesetting may shift coordinates. Follow the internal links to the caption and data."""
    import pypdf
    import pypdfium2 as pdf

    doc = pypdf.PdfReader(io.BytesIO(raw), strict=True)
    destinations = doc.named_destinations
    links = Counter()
    for page in doc.pages:
        for ref in page.get("/Annots", []):
            action = ref.get_object()["/A"]
            if action["/S"] == "/GoTo":
                name = str(action["/D"])
                require(name in destinations, f"{n} rebuilt broken destination")
                if name.startswith("table."):
                    links[name] += 1
    tables = {k: v for k, v in MARKS[n].items() if k.startswith("table.")}
    require(links == Counter({k: len(v[1]) for k, v in tables.items()}), f"{n} rebuilt table links")
    with pdf.PdfDocument(raw) as view:
        for name, (_, _, _, _, *probes) in tables.items():
            d = destinations[name]
            page_number = doc.get_destination_page_number(d)
            require(d.typ == "/XYZ" and 0 <= page_number < len(view), f"{n} rebuilt table destination")
            page = view[page_number]
            text = page.get_textpage()
            visible(text, float(d.left), float(d.top), probes)
            text.close()
            page.close()


def build_output(work, tag, row, raw):
    log = (work / "paper.log").read_text(errors="replace")
    blg = (work / "paper.blg").read_text(errors="replace")
    errors = re.findall(r"(?im)^.*(?:overfull \\[hv]box|undefined (?:references|citations)|missing character|"
                        r"(?:Citation|Reference) .* undefined|labels may have changed).*$", log)
    errors.extend(re.findall(r"(?im)^.*(?:Warning--|error message).*$", blg))
    require(re.findall(r"(?m)^Database file #\d+: (.+)$", blg) == ["references.bib"],
            f"{tag} bibliography database")
    rebuilt = (work / "paper.pdf").read_bytes()
    require(not errors and edition.pdf_uris(rebuilt) == edition.pdf_uris(raw), f"{tag} rebuild or URLs: {errors}")
    pages, metadata = edition.extract(rebuilt)
    require(len(pages) == row["pages"] and metadata["Title"] == row["title"]
            and all(row["version"] in p for p in pages), f"{tag} rebuilt pages or metadata")
    rebuilt_tables(rebuilt, row["number"])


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
