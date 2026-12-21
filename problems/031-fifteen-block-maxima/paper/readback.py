"""Read the published PDF with two engines and check the examples as sets of points."""
from collections import Counter
from itertools import combinations, combinations_with_replacement
import json
from pathlib import Path
import re
import sys
from unicodedata import normalize

import pypdf
import pypdfium2 as pdfium

ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT / "checks"))
import designs
import quints

TITLE = "The Maximum Order of a Pair Covering with Fifteen Blocks"
REPO = "https://github.com/troytsv/project-lemma"
TAG = "fifteen-block-maxima-v1.0.0"
RELEASE = f"{REPO}/releases/tag/{TAG}"


def check(ok, reason):
    if not ok:
        raise ValueError(reason)


def table3(page):
    head = "Type Copies Type Copies Type Copies\n"
    lines = re.split(r"\nT\s*able 3\.", page.split(head)[1])[0].strip().splitlines()
    check(len(lines) == 23, "Table 3 length")
    counts = [Counter(), Counter(), Counter()]
    for i, line in enumerate(lines):
        cols = line.split()
        ids = [0, 1, 2] if i < 14 else [0, 1] if i < 17 else [1]
        check(len(cols) == 2*len(ids), "Table 3 columns")
        for j, digits, freq in zip(ids, cols[::2], cols[1::2], strict=True):
            p = frozenset(int(c, 16) for c in digits)
            check(len(p) == len(digits) and p not in counts[j] and int(freq) > 0, "digits or count")
            counts[j][p] = int(freq)
    listed = designs.transcription()
    for row, key in zip(counts, [(15,19,6), (16,58,17), (16,89,26)], strict=True):
        b, v, k = key
        check(row == listed[key], f"Table 3 differs from formal data at {key}")
        blocks = designs.expand(row, v, k, b)
        check([len(x) for x in blocks] == [k-(v == 89 and i in (4,11,14)) for i in range(b)], "Table 3 loads")
        # A reduced capacity has to fail on these exact blocks.
        check(not designs.covers(blocks, v, k-1), "capacity control")
    return counts


def interval(text):
    match = re.search(r"109δ\)\s*=\s*\(([0-9, ]+)\)", text)
    values = list(map(int, match[1].split(",")))
    check(values == [2340, 2340, 2808, 2808, 3354, 21], "weights in interval example")
    graph = quints.parse("ab ab cd")
    eq, le, cost = quints.system(graph, (4,))
    at = lambda q: quints.value(q, values, 109)
    check(all(at(q) == 0 for q in eq) and all(at(q) <= 0 for q in le), "initial system")
    hi = 78*109
    lo = hi-at(cost)
    check((lo, hi) == (7878, 8502), "interval endpoints")
    sums = {t: sum(values[i] for i in t) for t in combinations(range(5), 3)}
    pairs = [p for p in combinations(range(5), 2) if p not in graph]
    missing = []
    for size in range(3):
        for forbidden in combinations(pairs, size):
            allowed = {n for t, n in sums.items() if not any(set(p) <= set(t) for p in forbidden)}
            if hi not in allowed:
                missing.append(forbidden)
                third_sum = 8970 if forbidden == ((0,4),(1,4)) else 8034
                check(allowed == {7488, 7956, third_sum} and lo < sums[0,2,3] < hi, "interval control")
    check(missing == [((0,4),(1,4)), ((2,4),(3,4))], "two obstructions")


def table5(text):
    total = [0]*5
    for label in quints.graphs:
        g = quints.parse(label)
        levels = [quints.level(g, e) for n in range(3)
                  for e in combinations_with_replacement(range(5), n)]
        row = [sum(j >= i for j in levels) for i in range(5)]
        printed = ", ".join(label.split()) + " " + " ".join(map(str, row))
        check(printed in text, f"Table 5 row {label}")
        total = [a+b for a, b in zip(total, row, strict=True)]
    check(total == [147,21,10,4,0] and "Total 147 21 10 4 0" in text, "Table 5 totals")


def verify_text(pages):
    check(len(pages) == 17, "page count")
    pages = [normalize("NFKC", p).replace("\r", "") for p in pages]
    compact = [" ".join(p.split()) for p in pages]
    for i, s in enumerate(compact, 1):
        check("Project Lemma 031 21 December 2026 · Version 1.0.0" in s, f"page {i}: edition")
        check(not re.search(r"[\0-\x08\ufffd]", pages[i-1]), f"page {i}: encoding")

    def contains(i, *strings):
        for s in strings:
            check(s.replace(" ", "") in compact[i-1].replace(" ", ""), f"page {i}: {s}")
    citation = (ROOT / "CITATION.cff").read_text(encoding="utf-8")
    abstract, = re.findall(r"^abstract: (.+)$", citation, re.M)
    contains(1, TITLE, "Abstract " + json.loads(abstract) + " Keywords",
             "a = ⌊5k/24⌋, B(k) = max{3k + ⌊9a/5⌋, 4k − 3(a+1)}.",
             "Theorem 1. For every integer k ≥ 13, N(k) = B(k) except that N(26) = 86. "
             "The least K for which N(k) = B(k) at every k ≥ K is 27.",
             "Corollary 2. For 2 ≤ k ≤ 12, N(k) = B(k). Also N(0) = N(1) = 1.",
             "Theorem 3. We have C(57,17,2)=C(87,26,2)=16. In each case fifteen blocks suffice "
             "with the same total of 15k places if the sizes are k+1, k−1 and thirteen copies of k.")
    for start in (2, 15):
        ks = range(start, start+13)
        row = "k " + " ".join(map(str, ks)) + " N(k) " + " ".join(str(designs.answer(k)) for k in ks)
        check(row in compact[0].replace("N (", "N("), "Table 1")
    contains(2, "Theorem 4. Let an intersecting family of nonempty subsets of fifteen labels "
             "have positive real weights, with loads at most k > 0. Suppose 26W ≥ 87k.",
             "Every compatible four belongs to these nine.")
    contains(3, "B(26) = max{78+9,104−18} = 87", "5 · 87 − 15 · 26 = 45 = 9 · 5",
             "Full class A, secondary line B1, dummy X", "{A0, A1, A2, B1, X}")
    contains(4, "3(10m + 6) + 24 ≤ 33r", "72 ≤ 66", "This excludes 87 points.")
    for k in (17, 26):
        w = designs.grid(k)
        row = "k = " + str(k) + " " + " ".join(map(str, [w[0], *w[9:16]]))
        check(row in compact[4], "Table 2")
    contains(6, "labels 4, B and E have load 25 and the other thirteen have load 26.",
             "AYZ(6), BYZ(4), CXZ(7), DXY(7), BA1X(2) and BA2X(1)",
             "AYZ, AXZ, BYZ, CXZ, DXY multiplicities 2, 3, 10, 10, 11.",
             "Add one ABjX and one ACjY for each j = 0,1,2.",
             "3+10+11+3=27, 2+10+11+3=26 and 2+3+10+10=25.")
    contains(7, "if 23W ≥ 77k, all nine grid fours are compatible. If 23W > 77k, all nine occur.",
             "26W − 87k = t − 61, 77k − 23W = 54")
    for t, bound in enumerate(("8.5","17","25.5","34","34"), 9):
        contains(12, f"{t} {261-17*t} {17*t-135} ≥ {bound}")
    table5(compact[14])
    contains(16, "109F = 624", "7488, 7956 and 8970", "ace, ade, bce, bde", "sum 7956.",
             "except at 3, 6, 7, 12", "This build does not rerun those proofs.")
    interval(compact[15])
    contains(17, RELEASE, "Contributions. Troy Valiyaparampil", "OpenAI Codex", "C(40,12,2)", "Hexagon 2612.04150v2")
    return table3(pages[5])


def figure(page):
    text = page.get_textpage()

    def centres(symbol):
        find = text.search(symbol, match_case=True)
        points = []
        while item := find.get_next():
            left, bottom, right, top = text.get_charbox(item[0])
            points.append(((left+right)/2, (bottom+top)/2))
        return points

    dots = centres("•")
    rings = centres("\u20dd")
    check((len(dots), len(rings)) == (9,3), "Figure 1 symbols")
    xx = sorted(x for x, y in dots)[1::3]
    yy = sorted(y for x, y in dots)[1::3]
    img = page.render(scale=3)
    def rgb(x, y):
        i = (img.height-1-int(3*y))*img.stride + int(3*x)*img.n_channels
        return tuple(img.buffer[i:i+3][::-1])
    for x in xx:
        for y in yy:
            check(any(abs(a-x)<1 and abs(b-y)<1 for a, b in dots), "Figure 1 grid")
        check(any(abs(a-x)<1 and abs(b-yy[1])<1 for a,b in rings), "circled row B1")
        for y, z in zip(yy, yy[1:]):
            check(max(rgb(x, (y+z)/2)) < 150, "vertical line")
    for x, u in zip(xx, xx[1:]):
        for i, y in enumerate(yy):
            value = rgb((x+u)/2, y)
            target = (24,91,97) if i == 1 else (255,255,255)
            check(all(abs(a-b) <= 3 for a,b in zip(value, target, strict=True)), "horizontal line B1")


def links(reader):
    root = f"{REPO}/blob/{TAG}/problems/031-fifteen-block-maxima"
    expected = {f"{root}/{path}" for path in (
        "README.md", "Statement.lean", "checks/designs.py", "checks/quints.py",
        "formal/Minimum78.lean", "formal/Shape78.lean", "formal/Spectrum78.lean", "formal/TransferOne78.lean")}
    expected.update([RELEASE,
        "https://creativecommons.org/licenses/by/4.0/",
        "https://www.coveringrepository.com/systems.aspx?k=17&m=2&t=2",
        "https://arxiv.org/abs/2309.00213v1", "https://doi.org/10.5281/zenodo.24119701",
        "https://github.com/Meliwat/covering-hunt/blob/master/records/C70_21_2_b15.txt",
        "https://irsi.ai/tables.html", "https://quantavane.com/results/coverings/c-70-21-2/",
        "https://hexagonmath.org/2612.04150v2",
        f"{REPO}/releases/tag/cover-23-7-2-v1.0.0", f"{REPO}/releases/tag/cover-40-12-2-v2.0.4",
        f"{REPO}/releases/tag/fifteen-block-coverings-v1.0.4", f"{REPO}/releases/tag/mills-14-v1.0.4"])
    names = reader.named_destinations
    external, internal = set(), set()
    for page in reader.pages:
        for ref in page.get("/Annots", []):
            action = ref.get_object()["/A"]
            if action["/S"] == "/URI":
                external.add(action["/URI"])
            else:
                check(action["/S"] == "/GoTo", "unexpected link action")
                key = action["/D"]
                check(key in names and reader.get_destination_page_number(names[key]) in range(17), f"bad link {key}")
                internal.add(key)
    check(external == expected, f"external targets changed: {external ^ expected}")
    for kind, numbers in {"table": range(1,6), "figure": [1], "algorithm": [1], "theorem": [1,3,4,6],
                          "corollary": [2], "lemma": [5,7,8,9,10,11]}.items():
        for n in numbers:
            check(f"{kind}.{n}" in internal, f"uncited {kind} {n}")
    check(all(f"equation.{i}" in internal for i in range(1,18)), "equation references")
    check(sum(k.startswith("cite.") for k in internal) == 9, "references")


def main(pdf):
    r = pypdf.PdfReader(pdf)
    check(r.metadata.title == TITLE and r.metadata.author == "Troy Valiyaparampil", "title or author")
    rows = verify_text([p.extract_text() for p in r.pages])
    links(r)
    with pdfium.PdfDocument(pdf) as doc:
        check(verify_text([p.get_textpage().get_text_bounded() for p in doc]) == rows, "reader disagreement")
        figure(doc[2])
    print("Both readers verified the abstract, main claims, tables, constructions, interval example and edition.")
    print("Checked the rendered grid and all link destinations.")


if __name__ == "__main__":
    main(Path(sys.argv[1]) if len(sys.argv) == 2 else Path(__file__).with_name("paper.pdf"))
