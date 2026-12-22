"""Compare two PDF readers and inspect the rendered five-cycle in Figure 1."""
import argparse
from pathlib import Path
import re
from unicodedata import normalize

import pypdf
import pypdfium2 as pdfium

PAPER = Path(__file__).resolve().parent
TITLE = "Regular Nut Graphs of Odd Order with Two Vertex Orbits and Three Edge Orbits"
AUTHOR = "Troy Valiyaparampil"
KEYWORDS = "nut graphs, regular graphs, edge orbits, least prime factor, natural density"
ABSTRACT = "For almost every odd order n, the least degree of a regular nut graph with two vertex orbits and three orbits of undirected edges under the full automorphism group is twice the least prime factor of n. We take natural density among positive odd integers. For each fixed positive even degree, existence agrees outside a set of density zero with having a prime factor in common with the order. Among odd multiples of seventeen, degree 34 occurs with limiting proportion one and is least with limiting proportion 384/1001. Fix a positive integer-valued function f(n)=o(n²) and a degree bound. At almost every odd order n, each allowed degree up to that bound, as well as the least degree, has at least f(n) isomorphism classes. We count the successful step pairs in two constructions and recover them from the unlabelled graph for fixed auxiliary data. Degree six occurs exactly at three times an odd composite number."
HEADER = "Project Lemma 033 21 December 2026 · Version 1.0.0"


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
    check(len(pages) == 12, "page count")
    for i, t in enumerate(pages,1):
        check(t.startswith(compact(HEADER)) and t.endswith(str(i)), f"running matter on {i}")
        check("??" not in t and "�" not in t and all(ord(c)>31 for c in t), f"text quality on {i}")
    samples = {
        1: [TITLE+AUTHOR+"Independent researcher", "Abstract"+ABSTRACT+"Keywords",
            "d>0, 2|d, gcd(n,d)>1.", "all but at most εX of the first X odd orders",
            "M(n)=2l(n) and AM(n)(n)≥cn2", "at least k distinct degrees d>L",
            "The constant c in the theorem may depend on ε."],
        2: ["For odd n and d≤8, Ad(n)>0 if and only if d=6 and n=3uv",
            "1−2φ(d)d (d>0 even)", "Pr(M(n)>2D)=2φ(D!)D!", "Pr(M(pn)=2p)=2φ((p−1)!)(p−1)!",
            "119 vertices", "It does not contribute to any Ad(119)"],
        3: ["nk=d|X|", "n(d−k)=d|Y|", "the neighbours are μ(y)±c", "identical neighbours"],
        4: ["gcd(r,t2−1,b2−1)=1", "A2h(hqr)≥G(r)≥r2/40", "no coprimality requirement"],
        5: ["AB=C2", "even if q|r", "equality in the last relation"],
        6: ["1445 vertices of degree 34", "32−2·16=0", "only (1,1) fails",
            "(1,0)U=(0,1)V=(0,4)34012", "(3+4)/2=1", "(1+2)/2=4",
            "Distance between midpoints (1,2)12 (2,1)21 (2,2)11"],
        7: ["q>h,h−1|q−1,w>8B2,B|w−1,gcd(r,qw)=1", "A2hB(hqwr)≥G(r)≥r2/40"],
        8: ["cos(tθ)cosθ=cos2(bθ)", "δ=(1,1)", "f(z,a)=α+cz"],
        9: ["G(r)=14(r2∏p|r(1−4p2)−2r+1)≥(r−1)(r−3)12", "at r=9 the formula gives seven pairs"],
        10: ["3841001", "It places no primality condition on n", "nj(i)=2(aj+bji)+1,aj≥0,bj≥1"],
        11: ["n mod 15 degree at n degree at n+2 3 6 10 10 10 6", "2/15, different from (7/15)2",
             "does not decide existence at every individual order 17p", "OpenAI Codex"],
        12: ["Bašić", "Fowler", "Rozman", "Šparl", "Project Lemma 032"]}
    for n, expected in samples.items():
        for s in expected:
            check(compact(s) in pages[n-1], f"page {n} missing {s}")


def challenge(pages):
    for n,before,after in [(1,"positiveoddintegers","positiveintegers"),
                           (1,"M(n)=2l(n)","M(n)=3l(n)"), (2,"3uv","3u"),
                           (4,"r2/40","r2/20"),(6,"(2,1)21","(2,1)12"),(7,"8B2","8B"),
                           (9,"1−4p2","1−2p2"), (10,"3841001","3851001"), (11,"2/15","7/15")]:
        changed = pages.copy()
        changed[n-1] = changed[n-1].replace(before,after,1)
        try:
            verify_text(changed)
        except ValueError as err:
            check(f"page {n} missing" in str(err), f"unexpected failure {err}")
            continue
        raise ValueError(f"accepted a changed reading on page {n}")


def figure(page, wrong=False):
    t = page.get_textpage()
    for x,y,label in [(211,432,"(1,0)"),(121,391,"U=(0,1)"),(306,391,"V=(0,4)")]:
        check(compact(t.get_text_bounded(x-27,y-8,x+27,y+8)) == label, label)
    labels = []
    for x in range(92,333,60):
        labels.append(int(compact(t.get_text_bounded(x-6,336,x+6,347))))
    check(labels == [3,4,0,1,2], "order on cycle")
    bitmap = page.render(scale=3,grayscale=True)
    try:
        def crossings(y):
            points=[]
            for x in range(80*3,343*3):
                if bitmap.buffer[(792-y)*3*bitmap.stride+x]<207:
                    if not points or x-points[-1][-1]>3:
                        points.append([])
                    points[-1].append(x)
            return [(min(c)+max(c))/6 for c in points]

        for y,expected in [(417,(165,258)),(406,(139,283)),(329,(94,329)),(319,(130,292)),(316,(211,))]:
            found = crossings(y)
            check(len(found) == len(expected) and all(abs(a-b)<2 for a,b in zip(found,expected)),
                  f"upper edges or closing arc at height {y}")
        for x in range(121,330,60):
            check(any(bitmap.buffer[j*bitmap.stride+x*3] < 207 for j in range(449*3,453*3)),
                  "missing horizontal edge")
        upper,lower = crossings(375),crossings(355)
        check(len(upper) == len(lower) == 4, "four mixed edges")
        for i,(a,b) in enumerate(zip(upper,lower)):
            # Extend the straight segment to the row of centres.
            x = b+(341-355)*(a-b)/20
            pos = round((x-92)/60)
            check(0<=pos<5 and abs(x-92-60*pos)<9, "mixed endpoint location")
            z = (1,4)[i//2]
            offset = 1 if wrong else 2
            check((labels[pos]-z)%5 in {offset,5-offset}, "mixed step")
    finally:
        bitmap.close()


def links(reader):
    expected = {
        "https://doi.org/10.37236/12619", "https://doi.org/10.1007/s10801-025-01492-6",
        "https://doi.org/10.7151/dmgt.2283", "https://doi.org/10.7151/dmgt.2634",
        "https://arxiv.org/abs/2508.17842v2", "https://hexagonmath.org/2612.04558v1",
        "https://www.math.tau.ac.il/~rudnick/courses/sieves2015/fixed%20progressions.pdf"}
    base = "https://github.com/troytsv/project-lemma/releases/tag/"
    expected.update(base+tag for tag in ("nut-graphs-order-19n-v1.0.5","nut-graph-orders-v1.0.0",
                                        "nut-graphs-order-17n-v1.0.0"))
    tag = "regular-nut-graphs-odd-order-v1.0.0"
    expected.add(base+tag)
    paper = f"https://github.com/troytsv/project-lemma/blob/{tag}/problems/033-regular-nut-graphs-odd-order/"
    expected.update(paper+path for path in ("Statement.lean","formal/NutDegreeSpec.lean",
                                            "checks/verify.py","checks/README.md"))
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
                check(key in names and reader.get_destination_page_number(names[key]) in range(12), f"bad link {key}")
                internal.add(key)
    check(external == expected, f"external targets changed: {external ^ expected}")
    # The two TeX toolchains name shared theorem counters differently.
    def target(page, *keys):
        labels = set(keys) & internal
        check(len(labels) == 1, f"missing or ambiguous target for {keys}")
        check(reader.get_destination_page_number(names[labels.pop()]) == page-1, f"page for {keys}")
    for key in ("figure.1","table.1"):
        target(6,key)
    for j,n in [(1,1),(2,2),(4,4),(6,7)]:
        target(n,f"theorem.{j}")
    target(2,"corollary.3","theorem.3")
    target(6,"example.5","theorem.5")
    target(9,"lemma.8","theorem.8")
    for j,(s,n) in enumerate(((1,1),(1,2),(1,2),(1,2),(2,3),(3,4),(3,5),(4,7),(4,7),(5,9),(6,10)),1):
        target(n,f"equation.{s}.{j}",f"equation.{j}")
    check(len([k for k in internal if k.startswith("cite.")]) == 8, "reference count")


def main(pdf):
    r = pypdf.PdfReader(pdf)
    check(r.metadata.title == TITLE and r.metadata.author == AUTHOR, "title or author")
    check(r.metadata.get("/Keywords") == KEYWORDS and "Prescribed regular degrees" in r.metadata.subject, "metadata")
    for page in r.pages:
        for key,font in page["/Resources"]["/Font"].items():
            check("/ToUnicode" in font.get_object(), f"missing Unicode map on {key}")
    marks = [compact(p.extract_text()) for p in r.pages]
    verify_text(marks)
    links(r)
    challenge(marks)
    with pdfium.PdfDocument(pdf) as doc:
        other = [compact(p.get_textpage().get_text_bounded()) for p in doc]
        verify_text(other)
        check(other == marks, "reader disagreement")
        challenge(other)
        figure(doc[5])
        try:
            figure(doc[5], wrong=True)
        except ValueError as err:
            check(str(err) == "mixed step", f"unexpected failure {err}")
        else:
            raise ValueError("accepted mixed step one in Figure 1")
    print("PASS two PDF readers, 12 pages, links, Figure 1, Table 1, statements and limits.")
    print("Rejected 18 altered text readings and a wrong mixed step on the drawing.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("pdf", type=Path, nargs="?", default=PAPER/"paper.pdf")
    main(parser.parse_args().pdf)
