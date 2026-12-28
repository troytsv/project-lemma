"""Validate the printed paper with two PDF readers and reconstruct its finite tables."""
from itertools import combinations, product
from math import comb
from pathlib import Path
import re
import unicodedata

from pypdf import PdfReader
import pypdfium2 as pdfium

PDF = Path(__file__).with_name("paper.pdf")
RELEASE = "https://github.com/troytsv/project-lemma/releases/tag/"
TAG = "lost-diagonal-sums-v1.0.1"
TITLE = "Lost diagonal sums and reflections in prime fields"


def compact(s):
    return "".join(unicodedata.normalize("NFKC", s).split())


def metadata(reader):
    m = reader.metadata
    assert m.title == TITLE and m.author == "Troy Valiyaparampil"
    assert "prime fields" in m.subject
    for term in ("restricted sumsets", "arithmetic progressions", "sums of dilates",
                 "additive energy", "MSC 11B75", "11B25"):
        assert term in m["/Keywords"]
    dest = {k: reader.get_destination_page_number(v)+1 for k,v in reader.named_destinations.items()}
    for key,pages in (("table", [4,6,6,7]), ("figure", [3]), ("theorem", [1,2,2,3,7,8])):
        assert [dest[f"{key}.{i}"] for i in range(1,len(pages)+1)] == pages
    cites = {k for k in dest if k.startswith("cite.")}
    assert len(cites)==15 and all(dest[k]==10 for k in cites)
    links, internal = [], set()
    for p in reader.pages:
        assert all("/ToUnicode" in f.get_object() for f in p["/Resources"]["/Font"].values())
        for ref in p.get("/Annots", []):
            action = ref.get_object()["/A"]
            if action["/S"] == "/URI":
                links.append(action["/URI"])
            else:
                assert action["/S"]=="/GoTo" and dest[action["/D"]] in range(1,11)
                internal.add(action["/D"])
    assert cites | {"figure.1","table.1","table.2","table.3","table.4"} <= internal
    expected = {"https://oeis.org/A341584", "https://www.cs.umd.edu/~gasarch/papers/3apI.pdf#page=33"}
    expected.update(RELEASE+t for t in [TAG, "sparse-critical-sumsets-v2.0.6",
                    "four-point-restricted-sums-v1.0.5", "six-point-reflections-v2.0.5"])
    expected.update("https://arxiv.org/abs/"+a for a in ["2606.30186v1","1203.2659v2","1308.5248",
                    "2609.14544v1","2609.10148v4","2609.10148v5","1101.3507v3","2612.06900v1","2609.23343v1"])
    expected.update("https://doi.org/"+d for d in ["10.1006/jnth.1996.0029","10.1017/S0963548312000466",
                    "10.1016/j.jcss.2007.06.002","10.1112/S002557931500039X","10.1016/j.jcta.2008.08.005",
                    "10.5802/jtnb.485","10.1007/s00493-012-2818-5"])
    assert set(links)==expected and links.count(RELEASE+TAG)==1


def marked_set(t, name):
    s = re.search(re.escape(name) + r"=\{([−\d,]+)\}", t)[1]
    return {int(x) for x in s.replace("−","-").split(",")}


def outputs(A, p=None):
    return {(2*a-b)%p if p else 2*a-b for a in A for b in A if a != b}


def example(t):
    S = marked_set(t[0],"S")
    V = S | {int(re.search(r"V=S∪\{(\d+)\}",t[0])[1])}
    O = outputs(S,19)
    assert len(S)==6 and O==marked_set(t[1],"O(S)") and set(range(19))-O==V
    assert "(S,V),(V,S)or(V,V)" in t[0]
    lost = {int(x) for x in re.search(r"summandsremoves([\d,]+),exactly",t[0])[1].split(",")}
    for A,B in product((S,V),repeat=2):
        sums = {(a+b)%19 for a in A for b in B}
        restricted = {(a+b)%19 for a in A for b in B if a!=b}
        assert sums-restricted==lost=={2*x%19 for x in S}
        assert len(sums)==19 and (len(A|B)+2*len(lost)==19)==(V in (A,B))
    assert "•→•→••→•→•013121415d2d2ddFigure1." in t[2]
    for d,edges in enumerate(({(0,1),(14,15)},{(1,3),(12,14)},{(0,3),(12,15)}),1):
        assert {(a,b) for a,b in product(S, repeat=2) if (b-a)%19==d}==edges
    Y = marked_set(t[6],"Y")
    assert {(x+19)%19 for x in Y}==S and "5and−2−tgivet=−7" in t[6]
    assert set(range(-9,14))-(Y|outputs(Y))=={-2,8,12}
    assert "atleasttwentydistinctresiduesforp≥23" in t[6]


def sidon(page):
    rows = []
    for p,a in ((31,3),(31,5),(41,1)):
        D = {b*sgn*pow(2,j,p)%p for b in (1,a) for sgn in (-1,1) for j in range(10)}
        pool = sorted(x for x in D if x-1 in D and x not in (2,p-1,(p+1)//2))
        label = "H(1)" + (f"∪H({a})" if a!=1 else "")
        rows.append(f"{p}{label}" + ",".join(map(str,pool)) + str(comb(len(pool),3)))
        for triple in combinations(pool,3):
            C = {0,1,*triple}
            O = outputs(C,p)
            assert C&O or len(O)>=11
    assert "candidatestriples"+"".join(rows)+"Foreach" in page


def forms(page, instructions):
    # Derive the listed omissions greedily. Work with pairs (slope,constant).
    def line(entry):
        if entry.startswith("t"):
            return 1,int(entry[1:] or 0)
        return 0,int(entry)

    rows = ["3,t","t,t+2","3,4,t","3,-2,t","3,t,t+1","3,t,t+2",
            "3,4,t,t+2","3,-2,t,t+1","3,t,t+1,t+3","3,t,t+2,t+3"]
    printed, skipped = [], {}
    for label,extra in zip(("4a","4b","5a","5b","5c","5d","6a","6b","6c","6d"),rows,strict=True):
        L = [line(x) for x in ("0,1,"+extra).split(",")]
        n = len(L)
        small,k = {4:(11,12),5:(17,16),6:(19,19)}[n]
        assert str(n)==label[0]
        F = sorted({(2*s-r,2*v-u) for (s,v),(r,u) in product(L,repeat=2)})
        kept, count = [], 0
        for pos,(s,v) in enumerate(F,1):
            plus = 0
            for r,u in kept:
                b,a = s-r,v-u
                if b==0:
                    if not 0<abs(a)<23:
                        break
                    continue
                assert 0<abs(b)<23
                Y = {b*c-a*d for d,c in L}
                if len(Y)<n or Y&outputs(Y):
                    continue
                Z = sorted(Y | outputs(Y))
                if not any(y-x<=22 for x,y in zip(Z,Z[k-1:])):
                    break
                plus += 1
            else:
                kept.append((s,v))
                count += plus
                if len(kept)==k:
                    break
                continue
            skipped.setdefault(label,[]).append(pos)
        assert len(kept)==k
        hits = []
        for p in (11,13,17,19):
            if p>=small:
                for t in range(p):
                    C = {(s*t+v)%p for s,v in L}
                    O = outputs(C,p)
                    if len(C)==n and not C&O and n+len(O)<k:
                        hits.append(f"({p},{t})")
        printed.append(label+extra.replace("-","−")+f"{k}{len(F)}{count}"+(",".join(hits) or "none"))
    assert skipped=={"6a":[7,9,17,19],"6d":[9,17]}
    assert "7,9,17,19inrow6aand9,17inrow6d" in instructions
    assert "Small-primesurvivors"+"".join(printed) in page


def check(pages):
    t = [compact(x) for x in pages]
    assert len(t)==10
    s = "".join(t)
    assert not any(ord(c)<32 or c=="�" for c in s)
    assert [s.count(c) for c in "∔−≤≥→±∑⌊⌋"] == [7,115,77,66,13,1,10,4,4]
    assert all(p.startswith("ProjectLemma03028December2026·Version1.0.1") and p.endswith(str(i))
               for i,p in enumerate(t,1))
    assert compact(TITLE) in t[0] and "e=|A+B|−|A∔B|,U=A∪B" in t[0]
    assert "Ife≥5,then|U|+2e≤p." in t[0] and "3e(e−1)<(e+3)(p−|U|)" in t[0]
    assert "Forn≥5onehas|R(C)|≥3n." in t[1] and "O(C)∩U=∅" in t[1]
    assert "2(x+y)≤n+z" in t[2] and "X≡T(mod8)" in t[2]
    example(t)
    assert ("54i2+i02i2+2i622i−[iodd]04i−2[iodd]72(0,1,4,5)3[i=3](0,2,8,13)"
            "72(0,3,4,3)5[i=3](0,6,8,11)845i−3[i=4]6[i=4]10i") in t[3]
    assert "n=33,p=193" in t[4] and "1,−1,108" in t[4]
    sidon(t[5])
    forms(t[5],t[6])
    assert "37{0,1,3}433≥11{0,1,3}5p−5411Q1174413Q1366or7" in t[6]
    for p in (11,13):
        Q = marked_set(t[6],f"Q{p}")
        assert len(Q)==4 and len(outputs(Q,p))==(7 if p==11 else 6)
    assert "n=|B|≥3,and|A∔B|≤k+n−2.Then|A+B|≤p−2" in t[7]
    assert "1.k+2n≤p+1.2.n≥6andk+2n≤p+2.3.2k+3n+9≤2p" in t[7]
    assert "cyclicmaximaare4,4,5,6,6,8,8" in t[8]
    expected_credit = compact(
        "Troy Valiyaparampil directed the research and set the verification standards. "
        "OpenAI Codex developed the proofs, wrote the Lean formalization and checking programs, "
        "ran the checks and drafted the paper. "
        "Gemini Neon reviewed the mathematics and presentation of version 1.0.0.")
    assert t[9].split("Contributions.")[1].split("References")[0] == expected_credit
    assert RELEASE+TAG in t[9] and "Withdrawn3December" in t[9]
    return t


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O")
    reader = PdfReader(PDF)
    metadata(reader)
    first = check([p.extract_text() for p in reader.pages])
    with pdfium.PdfDocument(PDF) as pdf:
        second = check([p.get_textpage().get_text_bounded() for p in pdf])
    assert first==second
    print("Both readers agree after NFKC and space removal. Checked ten pages,")
    print("four tables, Figure 1, worked examples, signs, metadata and links.")
