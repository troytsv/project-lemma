"""Read the edition with two PDF engines and reconstruct its tables and Figure 1."""
import argparse
from pathlib import Path
import re
from unicodedata import normalize

import pypdf
import pypdfium2 as pdfium

PAPER = Path(__file__).resolve().parent
TITLE = "Sharp Degree Bounds for Nut Graphs of Order 17n with Two Vertex Orbits and Three Edge Orbits"
AUTHOR = "Troy Valiyaparampil"
ABSTRACT = (
    "A nut graph has a one-dimensional adjacency kernel with a generator nonzero at every vertex. "
    "We study order 17n for odd n ≥ 3, requiring two vertex orbits and three undirected edge orbits. "
    "We classify existence with seventeen equal cells permuted by a group realizing those orbits. "
    "For prime n = p > 17 the least possible maximum degree under this condition is the least of 18, 20, 24, 26 allowed by divisibility of p−1 by 3, by 4 or 5, by 7, or by 13, respectively. "
    "If none applies, no such partitioned example exists. "
    "All four bounds are sharp infinitely often even without the partition condition. "
    "More precisely, for any fixed degree bound the same classification holds without a partition at all sufficiently large primes, with an explicit cutoff. "
    "The proof constructs a coordinate over the prime field from harmonic functions and recovers cells using the adjacency kernel. "
    "The results leave unrestricted existence at large degrees open."
)
KEYWORDS = "nut graphs, vertex orbits, edge orbits, circulants, harmonic functions"
REPO = "https://github.com/troytsv/project-lemma"
TAG = "nut-graphs-order-17n-v1.0.1"
RELEASE = f"{REPO}/releases/tag/{TAG}"


def check(test, message):
    if not test:
        raise ValueError(message)


def compact(s):
    s = normalize("NFKC", s).replace("\xad", "")
    s = re.sub(r"(?<=[a-z])-\s*\n(?=[a-z])", "", s)
    # PDFium marks a discretionary line-break hyphen this way.
    s = re.sub(r"(?<=[a-z])\x02(?=[a-z])", "", s)
    return re.sub(r"\s+", "", s)


def verify_text(pages):
    check(len(pages) == 17, "pagination changed")
    pp = list(map(compact, pages))
    for i, page in enumerate(pp, 1):
        check(page.startswith("ProjectLemma03228December2026·Version1.0.1")
              and page.endswith(str(i)), f"running head or page number {i}")
        check(not any(ord(c) < 32 or c == "\ufffd" for c in page), f"control character on page {i}")
    check(compact(TITLE + AUTHOR + "Independent researcher") in pp[0], "title and byline")
    check(pp[0].partition("Abstract")[2].partition("Keywords")[0] == compact(ABSTRACT), "abstract")
    check(compact(KEYWORDS) in pp[0], "keywords")
    required = {
        1: ["each contained in a vertex orbit, and a group of automorphisms permuting the cells.",
            "The group must have the same orbits as the full automorphism group on vertices and on undirected edges.",
            "n is composite, n = 3, or q | n − 1 for some q ∈ {3,4,5,7,13}. (1)",
            "Use b(p)=∞ if there is no such entry.",
            "Table 1. Read each column separately. If several apply, take the smallest bound. "
            "condition 3|p−1 4|p−1 or 5|p−1 7|p−1 13|p−1 bound 18 20 24 26",
            "Theorem 2 (Equal cells). For odd n ≥ 3, there is a witness of order 17n with a cell system "
            "if and only if A(n) holds. Whenever one exists, one can be chosen with maximum degree at most 26. "
            "For a prime n = p > 17 and any nonnegative integer D, existence with a cell system and maximum "
            "degree at most D is equivalent to b(p) ≤ D."],
        2: ["Theorem 3 (Arbitrary actions). Let p > 17 be a prime and D a nonnegative integer. If "
            "p > 2(2D+1)17, (2) then a witness of order 17p with maximum degree at most D exists if and only "
            "if b(p) ≤ D. Each finite value of b(p) is the least possible maximum degree at infinitely many "
            "primes, and for every D there are infinitely many primes for which the bound D is impossible.",
            "For p=43 both 3 and 7 divide p−1. The minimum with cells is 18. For p=239 only 7 applies, "
            "giving 24, and for p=443 only 13 applies, giving 26. For p=167 none applies.",
            "2839=17·167", "2295 and 544", "Their Corollary 14 already gives 17n"],
        3: ["kl=mtc2, 0<c<g", "ζp=1 in C, we have ∑a∈S ζa ̸=0."],
        4: ["Table 2. The left and right degrees in the graph on 17p vertices are r+t and sq+m. In "
            "each row rsq=mt. The four deleted edges in the first row form a perfect matching. q R "
            "H m t r s left degree right degree"
            "3 K9 K4,4−4K2 9 8 8 3 16 18 "
            "5 KG(6,2) K2 15 2 6 1 8 20 "
            "7 K3 Heawood 3 14 2 3 16 24 "
            "13 Q 2K2 13 4 4 1 8 26",
            "From V the steps are in −S."],
        5: ["At p=7 take S={1,2,4} for the first row.",
            "A right label sees three eligible labels at each of three steps and nine neighbours across.",
            "The entries 1,−1 have zero neighbour sums", "u0123456v0123456u0123456v0123456Figure 1.",
            "Interchanging rows and negating indices sends the three edges on the left to the three on the right."],
        6: ["Table 3. Mixed offsets by left row and right column, followed by the twelve right "
            "adjacency masks. The least significant bit is column zero. E =",
            "L=(422,3205,2099,880,2604,285,1928,1347,233,3160,2754,1558).",
            "Table 4. Two motions. Add ei to the phase at left label i and send the label to αi. "
            "The map on right labels is β. α e β (0,2,3,1,4)(1,2,1,0,2)(5,4,3,7,6,8,1,2,0,10,11,9)"
            "(1,2,3,4,0)(2,1,2,1,0)(0,8,7,11,10,1,4,5,2,9,3,6)",
            "z=y+Eib", "90,90,180", "F2=3I+2J−2P", "(9,3,6,1,7,10,2,4,11,0,5,8)", "degrees 24,10."],
        8: ["Lemma 8 (Cell row sums). In (6), both a and b divide p−1."],
        9: ["mt ∤ 44rs. (7)", "Among the 31 tuples", "Table 5. Restrictions after the parity test, with the smaller side first. Each row "
            "gives a necessary condition on at least one of the two label degrees. (m,t) necessary "
            "alternative (1,16) s=4,8,12 (6,11) r=3 or s=6 (8,9) s=6"],
        10: ["(m,t,k,l)=(1,16,2,8), (r,s,a,b)=(1,1,2,8) or (1,2,2,4).",
             "Theorem 10. Let P be an automorphism of a connected graph of maximum degree at most D, "
             "with s≥1 cycles all of length p, a prime. Suppose D≥1 and p>2(2D+1)s. (8)",
             "f(Px)=f(x)+1", "f(gx)=ugf(x)+bg for all x."],
        12: ["For odd primes s,p and p>2(2D+1)s there is no regular witness of order sp and degree at most D.",
             "Lemma 12 (Recovery). Suppose either 1. none of 3,4,5,7 divides p−1, or 2. H⊆{1,−1}.",
             "Then the P-cycles form a cell system."],
        13: ["If α143=1, then α preserves each orbit of Lx."],
        14: ["v=ex−eax−ebx+eabx"],
        15: ["Corollary 14. If p>1616 and a witness of order 17p admits the affine coordinate and the order-p translation",
             "then b(p) is finite, with no degree bound assumed.",
             "If none of 3,4,5,7 divides p−1, the sizes are 4p,13p and the maximum degree is at least 26.",
             "k<m, with k|10 if m=11.", "There are 17 tuples."],
        16: ["The number retained with B(h,k+t) false is zero.", "6∤10", "Table 6. One progression for each degree and one where no fixed bound suffices. p mod "
            "5460 19 41 239 443 5459 b(p) 18 20 24 26 ∞",
             "The proof does not decide existence when the degree is allowed to grow without restriction.",
             "OpenAI Codex developed the new constructions", "Gemini Neon reviewed version 1.0.0.", RELEASE]
    }
    for number, fragments in required.items():
        for fragment in fragments:
            check(compact(fragment) in pp[number-1], f"p.{number} missing {fragment!r}")
    # Delimiters in the large matrix consist of pieces of TeX glyphs.
    digits = re.sub(r"[^0-9]", "", pp[5].split("E=", 1)[1].split(",L=", 1)[0])
    check(digits == "102012210120" "012110212002" "110102002122" "011122120020" "101020122102", "offsets")
    return pp


def figure(page, wrong=False):
    # Find the numbers by position, then follow the rendered strokes through
    # two horizontal slices. No use of the extracted caption for the edges.
    text = page.get_textpage()
    for x0, x1 in ((86, 300), (320, 530)):
        for y, row in ((261, "u"), (215, "v")):
            cells = compact(text.get_text_bounded(x0, y-7, x1, y+7))
            check(cells == row+"0123456", f"index row {cells}")
    bitmap = page.render(scale=3, grayscale=True)
    try:
        def crossings(y):
            points = []
            for x in range(90*3, 525*3):
                if bitmap.buffer[(792-y)*3*bitmap.stride+x] < 203:
                    if not points or x-points[-1][-1] > 2:
                        points.append([])
                    points[-1].append(x)
            check(len(points) == 6, "six edge crossings")
            return [(min(c)+max(c))/6 for c in points]
        low, high = crossings(234), crossings(246)
        # The long edge must pass between the ring at u=5 and the digit v=1.
        # At each cut through the arc, require two separated bands of ink.
        for x in range(487*3, 494*3):
            ys = [y for y in range(248*3, 257*3) if bitmap.buffer[(792*3-y)*bitmap.stride+x] < 203]
            check(sum(b-a >= 3 for a, b in zip(ys, ys[1:])) == 1, "edge to 6 touches ring at 5")
        check(all(bitmap.buffer[(792*3-y)*bitmap.stride+x] >= 203
                  for x in range(376*3, 382*3) for y in range(219*3, 221*3)), "digit 1 obscured")
    finally:
        bitmap.close()
    steps = {pow(2, j, 7) for j in range(3)}
    for i, (a, b) in enumerate(zip(low, high)):
        x0 = 116.6 if i < 3 else 350.8
        step = sorted(steps if i < 3 or wrong else {(-t)%7 for t in steps})[i%3]
        y0, y1 = (261, 215) if i < 3 else (215, 261)
        for y, x in ((y0, x0), (y1, x0+step*27.9)):
            check(abs(a+(y-234)*(b-a)/12-x) < 1.8, f"stroke {i+1} at {y}")


def links(reader):
    root = f"{REPO}/blob/{TAG}/problems/032-nut-graphs-order-17n/"
    expected = {root+path for path in ("Statement.lean", "README.md", "checks/verify.py", "formal/replay.py")}
    expected.update({RELEASE, f"{REPO}/releases/tag/nut-graphs-order-19n-v1.0.5",
                     "https://hexagonmath.org/2612.04558v1", "https://doi.org/10.7151/dmgt.2634",
                     f"{REPO}/releases/tag/nut-graph-orders-v1.0.0",
                     "https://doi.org/10.37236/12619", "https://doi.org/10.1007/s10801-025-01492-6",
                     "https://doi.org/10.1007/s00013-005-1421-z", "https://doi.org/10.1007/s00493-020-4295-6",
                     "https://arxiv.org/abs/math/0310200v1", "https://arxiv.org/abs/2508.17842v2",
                     "https://arxiv.org/abs/1908.06044v3"})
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
    # The two TeX toolchains name shared theorem counters differently.
    def target(page, *keys):
        labels = set(keys) & internal
        check(len(labels) == 1, f"missing or ambiguous target for {keys}")
        check(reader.get_destination_page_number(names[labels.pop()]) == page-1, f"page for {keys}")
    target(5, "figure.1")
    for j, page in enumerate((1, 4, 6, 6, 9, 16), 1):
        target(page, f"table.{j}")
    for j, page in ((2, 1), (3, 2), (10, 10)):
        target(page, f"theorem.{j}")
    for j, page in ((5, 3), (7, 7), (8, 8), (9, 9), (12, 12), (13, 13), (15, 15)):
        target(page, f"lemma.{j}", f"theorem.{j}")
    target(15, "corollary.14", "theorem.14")
    for j, (section, page) in enumerate(((1, 1), (1, 2), (1, 3), (1, 3), (2, 4), (3, 7),
                                        (4, 9), (5, 10), (6, 13), (6, 13), (6, 14), (7, 15)), 1):
        target(page, f"equation.{section}.{j}", f"equation.{j}")
    check(len([k for k in internal if k.startswith("cite.")]) == 7, "references")


def negative(pp):
    for n, before, after in [(1, "n≥3", "n≥5"), (2, "p>2(2D+1)17", "p>2(2D+1)16"),
                             (4, "Heawood314231624", "Heawood314231625"), (6, "3205", "3204"),
                             (6, "5,4,3,7", "4,5,3,7"), (9, "mt∤44rs", "mt∤4rs"),
                             (15, "4p,13p", "5p,12p"), (16, "5459", "5453")]:
        check(before in pp[n-1], f"reading control missing on page {n}")
        changed = pp.copy()
        changed[n-1] = pp[n-1].replace(before, after, 1)
        try:
            verify_text(changed)
        except ValueError:
            continue
        raise ValueError(f"changed reading accepted: {after}")


def main(pdf):
    r = pypdf.PdfReader(pdf)
    check(r.metadata.title == TITLE and r.metadata.author == AUTHOR, "title or author")
    check(r.metadata.get("/Keywords") == KEYWORDS and "Seventeen equal cells" in r.metadata.subject, "subject")
    for page in r.pages:
        for key, font in page["/Resources"]["/Font"].items():
            check("/ToUnicode" in font.get_object(), f"missing Unicode map on {key}")
    marks = verify_text([p.extract_text() for p in r.pages])
    links(r)
    negative(marks)
    with pdfium.PdfDocument(pdf) as doc:
        other = verify_text([p.get_textpage().get_text_bounded() for p in doc])
        check(other == marks, "reader disagreement")
        negative(other)
        # A correct page number alone can still put every row above the viewport.
        starts = ("Read each", "The left", "Mixed offsets", "Two motions", "Restrictions", "One progression")
        for i, start in enumerate(starts, 1):
            dest = r.named_destinations[f"table.{i}"]
            page = doc[r.get_destination_page_number(dest)]
            text = page.get_textpage()
            match = text.search(f"Table {i}. {start}", match_case=True).get_next()
            check(match and 0 < float(dest.top) - text.get_charbox(match[0])[3] < 14, f"Table {i} landing")
            text.close()
            page.close()
        figure(doc[4])
        try:
            figure(doc[4], wrong=True)
        except ValueError as e:
            check("stroke 4" in str(e), f"unexpected false-rule failure: {e}")
        else:
            raise ValueError("accepted a swap without index negation")
    print("Both readers matched all normalized text, theorem samples, examples, six tables and limitations.")
    print("Checked all PDF links and the six drawn edges in Figure 1. Rejected 16 readings and one false drawing rule.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("pdf", type=Path, nargs="?", default=PAPER/"paper.pdf")
    main(parser.parse_args().pdf)
