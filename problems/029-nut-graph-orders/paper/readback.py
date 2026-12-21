"""Read the edition with two PDF engines and reconstruct its tables and Figure 1."""
import argparse
from hashlib import sha256
from itertools import combinations
from pathlib import Path
import re
from unicodedata import normalize

import pypdf
import pypdfium2 as pdfium

PAPER = Path(__file__).resolve().parent
TITLE = "Nut Graphs with Two Vertex Orbits and Three Edge Orbits at 66 Prescribed Orders"
AUTHOR = "Troy Valiyaparampil"
KEYWORDS = "nut graphs, vertex orbits, edge orbits, adjacency nullity, incidence structures"
ABSTRACT = (
    "Each of the 66 orders in Table 5 of Rozman and Šparl admits a nut graph with exactly two vertex orbits and three undirected edge orbits under the full automorphism group. "
    "Fifteen orders follow from an earlier family and 22 from the published diagonal construction. "
    "For the other 29 we give graphs that cannot arise from the published orbital construction. "
    "In 27 cases the two vertex classes lie over points and unordered pairs. "
    "We characterize singularity for this construction and determine all its automorphisms, even when the two induced graphs are isomorphic. "
    "It yields three infinite families of odd multiples of 17, including an example on 2,839 vertices. "
    "A finite geometry and a construction with coupled coordinates give the last two orders. "
    "A Lean proof covers the listed orders. "
    "The extension to the entire interval of odd composite orders through 150,000 uses the earlier computation outside that list."
)
REPO = "https://github.com/troytsv/project-lemma"
TAG = "nut-graph-orders-v1.0.0"
RELEASE = REPO + "/releases/tag/" + TAG
# Independently transcribed in the journal's six rows, p. 814, Table 5.
ORDERS = [
    2839, 4313, 5377, 6103, 9101, 9557, 11153, 11761, 12631, 16711, 23237,
    24289, 25483, 27319, 28339, 30379, 34459, 37519, 38413, 42617, 45581, 45679,
    53821, 57103, 58939, 59953, 59959, 60163, 62203, 62809, 64963, 66691, 69521,
    69689, 71977, 72257, 77299, 79741, 79993, 81377, 81493, 84001, 86683, 92263,
    94901, 98029, 105181, 108733, 110333, 112183, 114181, 114223, 114817, 116059, 119467,
    120751, 127891, 129091, 129931, 133249, 137281, 137789, 139651, 140513, 143119, 145217,
]


def check(test, message):
    if not test:
        raise ValueError(message)


def compact(s):
    s = normalize("NFKC", s).replace("\x02", "").replace("\xad", "")
    s = re.sub(r"(?<=[a-z])-\s*\n(?=[a-z])", "", s)
    return re.sub(r"\s+", "", s)


def data_rows():
    lines = (PAPER / "paper.tex").read_text(encoding="utf8").splitlines()
    rows = []
    for line in lines:
        if re.match(r"^\d+ & (?:\d+|fixed|cycle) & ", line):
            line = re.sub(r"\\texttt\{([^}]+)\}", r"\1", line[:-2]).replace("---", "—")
            rows.append(tuple(x.strip() for x in line.split("&")))
    check(len(rows) == 39 and all(len(row) == 7 for row in rows), "source rows")
    return rows


def printed_rows(page, selector):
    found = []
    for line in page.splitlines():
        if re.match(selector, line.strip()):
            found.append(tuple(re.sub(r",\s+", ",", line.strip()).split()))
    return found


def tables(pages):
    labels = [(int(n), mark) for n, mark in re.findall(r"\b(\d{4,6})\s*([LPQBD])\b", pages[1])]
    check([n for n, _ in labels] == ORDERS, "Table 1 must be the exact published list")
    point = printed_rows(pages[9], r"^\d+\s+\d+\s+(meet|disj)\b")
    diagonal = printed_rows(pages[13], r"^\d+\s+(cycle|fixed)\b")
    check(len(point) == 27 and len(diagonal) == 12 and point + diagonal == data_rows(),
          "Table 2 or 3 changed or unreadable")
    groups = {"P": [], "D": [], "Q": [86683], "B": [119467]}
    for order, v, rule, _, _, left, right in point:
        v = int(v)
        m, r = map(int, left.split(","))
        t, s = map(int, right.split(","))
        d = 2*(v-2) if rule == "meet" else (v-2)*(v-3)//2
        pairs = v*(v-1)//2
        check(v >= 5 and v*m+pairs*t == int(order) and 2*m*t == d*r*s and v*m % pairs,
              f"point and pair calculation at {order}")
        groups["P"].append(int(order))
    for value, how, _, _, _, _, indices in diagonal:
        if indices != "—":
            for n in map(int, indices.split(",")):
                groups["D"].append(int(value)*(n if how == "cycle" else 1))
    factors = re.search(r"correspondingvaluesofnare([\d,]+)\.", compact(pages[13]))
    check(factors, "missing earlier cofactors")
    groups["L"] = [19*n for n in map(int, factors[1].split(","))]
    check(len(groups["L"]) == 15 and len(groups["D"]) == 22, "15 or 22 assignments")
    check(sorted((n, key) for key, nums in groups.items() for n in nums) == labels, "Table 1 key")
    return labels


def verify_text(pages):
    check(len(pages) == 15, "review new pagination")
    pp = list(map(compact, pages))
    for number, sheet in enumerate(pp, 1):
        check(sheet.startswith("ProjectLemma02921December2026·Version1.0.0")
              and sheet.endswith(str(number)), f"header/footer page {number}")
    check(compact(TITLE + AUTHOR + "Independent researcher") in pp[0], "title and byline")
    check(pp[0].partition("Abstract")[2].partition("Keywords")[0] == compact(ABSTRACT), "abstract")
    check(compact(KEYWORDS) in pp[0], "keywords")
    expected = {
        1: ["Theorem 1. Every order in Table 1 admits a nut graph with two vertex orbits and three edge "
            "orbits. For each of the 29 entries marked P, Q or B there is such a graph with no presentation, "
            "even after relabelling, by Construction 6 of Rozman and Šparl [5]."],
        2: ["positive constant row sum", "transitivity of the relation-preserving permutations",
            "when their points differ and their labels are related by R",
            "distinct pairs meeting in one point", "Disjoint means empty intersection",
            "exactly when i ∈ p, independently of labels"],
        3: ["Theorem 2. For either pair rule and v ≥ 5, the adjacency matrix of the graph just defined is "
            "singular if and only if 2mt = Drs. (1) Under this condition the kernel is spanned by the vector "
            "taking values −t on point vertices and r on pair vertices. The graph is a nut graph with two "
            "vertex and three edge orbits. Its full automorphism group is Sv × Aut(R) × Aut(S)."],
        4: ["Lemma 3. Suppose a graph from Construction 6 has two invariant parts P and Q × B, with Q, B "
            "nonempty. If vertices in different Q-blocks have different neighbourhoods in P, then |Q| divides |P|.",
            "−8+4·2=0", "−6+3·2=0", "If the pair rule alone changes to meet then D = 6"],
        5: ["S17 × Aut(R) × S4", "[5, Figure 3, p. 815]", "17·135=2295", "136·4=544", "degrees are 256 and 360",
            "−192+3·64=0", "−270+3·90=0", "220320,146880,24480"],
        6: ["order 180 and degree 60", "The 16-vertex graph nevertheless has a nonzero null vector"],
        9: ["The difference of the two unit vectors is another null vector"],
        12: ["85·975+136·28=86683", "4,928 and 10,725", "1,20,64", "16,120", "1,75,60", "9,9,10,10,9"],
        13: ["Lemma 4. Let a nonsingular simple graph", "Every vertex must have a neighbour in each other block",
             "1854·5=103·90", "degrees are 1944,108", "(−5,103)", "619(103+90)=119467"],
        14: ["4·18·35=35·72", "107·227=24289", "64·24·2300=575·6144", "6336 and 18975",
             "27+1+1=29 witnesses"],
        15: ["Of the 25 multiples of 17", "Whether every odd 17n with n ≥ 3 admits such a graph remains open here",
             "reported computation", "through 150,000", "OpenAI Codex", "Statement.lean", "formal/replay.py"],
    }
    for number, phrases in expected.items():
        for phrase in phrases:
            check(compact(phrase) in pp[number-1], f"page {number} missing {phrase!r}")
    check("".join(pp).count(RELEASE) == 1, "visible release address")
    return tables(pages)


def figure(page):
    # Read six disjoint regions in the printed coordinate system. Generate the
    # four required lists from the actual two label rules, without the caption.
    p = page.get_textpage()
    search = p.search("At a point")
    i, _ = search.get_next()
    y = p.get_charbox(i)[1]
    def field(a, b, depth):
        return compact(p.get_text_bounded(a, y-depth-7, b, y-depth+8))
    check(field(72, 125, 37) == "1a" and field(313, 360, 37) == "12", "central vertices")
    points = [str(i)+c for i in range(1,6) for c in "abc"]
    pairs = ["".join(t) for t in combinations("12345",2)]
    expected = ([x for x in points if x[0] != "1" and x[1] != "a"],
                [x for x in pairs if "1" in x],
                [x for x in points if x[0] in "12"],
                [x for x in pairs if set(x).isdisjoint("12")])
    found = tuple(field(a,b,h).split(",") for a,b in [(131,305),(374,541)] for h in [17,57])
    check(found == expected, f"Figure 1 lists {found!r}")
    check(all(len(x) == 2*len(z) for x,z in (expected[:2], expected[2:])), "weights")


def links(reader):
    root = f"{REPO}/blob/{TAG}/problems/029-nut-graph-orders/"
    expected = {root+path for path in ("Statement.lean", "README.md", "checks/verify.py", "formal/replay.py")}
    expected.update({RELEASE, f"{REPO}/releases/tag/nut-graphs-order-19n-v1.0.5",
                     "https://hexagonmath.org/2612.04558v1", "https://doi.org/10.7151/dmgt.2634",
                     "https://doi.org/10.37236/12619", "https://doi.org/10.1007/s10801-025-01492-6",
                     "https://arxiv.org/abs/1105.2673", "https://arxiv.org/abs/2508.17842v2",
                     "https://www.math.mun.ca/distanceregular/graphs/no%2B5-4.html",
                     "https://aeb.win.tue.nl/drg/graphs/VO.html",
                     "https://doc.sagemath.org/html/en/reference/graphs/sage/graphs/generators/classical_geometries.html"})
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
                check(key in names and reader.get_destination_page_number(names[key]) in range(15), f"bad link {key}")
                internal.add(key)
    check(external == expected, f"external targets changed: {external ^ expected}")
    # Versions of hyperref use different labels for equations and lemmas sharing
    # the theorem counter. Require the corresponding mathematical destination.
    required = {
        ("table.1",): 2, ("table.2",): 10, ("table.3",): 14, ("figure.1",): 4,
        ("theorem.1",): 1, ("theorem.2",): 3,
        ("theorem.3", "lemma.3"): 4, ("theorem.4", "lemma.4"): 13,
        ("equation.1.1", "equation.1"): 3, ("equation.1.2", "equation.2"): 4,
        ("equation.5.3", "equation.3"): 11,
    }
    for variants, page in required.items():
        labels = set(variants) & internal
        check(len(labels) == 1, f"missing or ambiguous destination {variants}")
        check(reader.get_destination_page_number(names[labels.pop()]) == page-1,
              f"wrong target page for {variants}")
    check(len([k for k in internal if k.startswith("cite.")]) == 6, "references")


def negative(pages):
    for i, old, new in [(0, "Each of the 66", "Each of the 65"), (0, "29 entries", "28 entries"),
                        (1, "2839P", "2839D"), (2, "Drs", "Dts"),
                        (9, "I3*K3*D6.2", "I3*K3*D6.3"), (13, "1499", "1497")]:
        altered = list(pages)
        check(old in pages[i], f"mutation precondition {old}")
        altered[i] = pages[i].replace(old, new)
        try:
            verify_text(altered)
        except ValueError:
            continue
        raise ValueError(f"altered PDF text passed: {new}")


def journal(path):
    check(sha256(path.read_bytes()).hexdigest() ==
          "a0fcc78fd2de90fe417e8c517f8373b1e9a12a5a5e22f53551fbc923e69075b5", "journal file")
    with pdfium.PdfDocument(path) as doc:
        page = doc[19].get_textpage().get_text_bounded()
        block = page.split("150 000).",1)[1].split("Table 5.",1)[0]
        values = [int(a+b) for a,b in re.findall(r"(\d{1,3})\s+(\d{3})", block)]
        check(values == ORDERS, "journal p. 814 Table 5")
        print("Matched all 66 ordered entries to the journal PDF.")


def main(pdf):
    r = pypdf.PdfReader(pdf)
    check(r.metadata.title == TITLE and r.metadata.author == AUTHOR, "title or author")
    check(r.metadata.get("/Keywords") == KEYWORDS and "point and pair" in r.metadata.subject, "subject")
    pages = [p.extract_text() for p in r.pages]
    marks = verify_text(pages)
    links(r)
    negative(pages)
    with pdfium.PdfDocument(pdf) as doc:
        other = [p.get_textpage().get_text_bounded() for p in doc]
        check(verify_text(other) == marks, "reader disagreement")
        figure(doc[3])
        negative(other)
    print("Both readers checked the abstract, two theorems, both lemmas, all 66 orders, 27 point rows, 12 diagonal rows,")
    print("15 earlier cofactors, incidence data, examples, limits and edition. Twelve changed readings rejected.")
    print("Figure 1 labels and all four neighbour lists match the rules. All PDF link targets checked.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("pdf", type=Path, nargs="?", default=PAPER/"paper.pdf")
    parser.add_argument("--journal", type=Path, help="optional version of record of Rozman and Šparl")
    args = parser.parse_args()
    main(args.pdf)
    if args.journal:
        journal(args.journal)
