"""Read-only comparison of the typeset manuscript with edition sources and data.
Requires Python 3.10 or later and pypdf 7.1.1. Does not compile or fetch anything.
"""
import argparse
import ast
from collections import Counter,defaultdict
from hashlib import sha256
from itertools import combinations,permutations,product
from math import gcd,isqrt
from pathlib import Path
import json
import logging
import re
import unicodedata
import pypdf
from pypdf import PdfReader

if not __debug__:
    raise SystemExit("Assertions required")
parser=argparse.ArgumentParser(description=__doc__)
parser.add_argument("--pdf",type=Path,required=True)
editions={
    # Printed date and the proof release cited by this specific manuscript.
    "2.0.1": ("12 December 2026", "2.0.0"),
    "2.0.2": ("13 December 2026", "2.0.2"),
    "2.0.3": ("13 December 2026", "2.0.3"),
    "2.0.4": ("13 December 2026", "2.0.4"),
    "2.0.5": ("19 December 2026", "2.0.5"),
    "2.0.6": ("28 December 2026", "2.0.6"),
}
parser.add_argument("--edition",choices=editions,default="2.0.6",
                    help="Expected manuscript edition (default: 2.0.6)")
args=parser.parse_args()
date,proof_version=editions[args.edition]
assert pypdf.__version__=="7.1.1", "Use the pinned PDF parser"

ROOT=Path(__file__).resolve().parents[1]
PINS={
    "formal/Edition019.lean": "781e959927f95ce3a4f503b8fe912640154b0ea9963b80c15e78bb3a535d950a",
    "formal/LiteralAudit.lean": "5e98d492b9c8326b500545c762da7586095ee7adfe5d4cd636c48300fa8dea3e",
    "formal/PrimeReflections.lean": "418c035f786e4c844835e35f506f2e75e4d1656bfac9c9eabfee0145643870ce",
    "formal/FiveData.lean": "94cb325fa85be45c71f8cbda70a441abcb6a01ffc73444e91608f156c9679f0c",
    "formal/Verified.lean": "6c9d0573df3c1004fe71c4f23fdfe08215256e3f9ca179d49b9c2c8fa116f422",
    "formal/ExactContract.lean": "fe34a9bf69ab0c94c8b3cd95e01a41ce6cfa3816017536cb5a29a2b1b0981754",
    "formal/DSharp.lean": "df6e6dec91b5199aa6d9f9bba24135062cf0c13238d1846ecaf361fa22a3eb62",
    "formal/Reps019.lean": "27c5b322921c4918b4fcd17e957267c45fb8df360902afc21e9f6f2de1ca2835",
    "formal/CoverE.lean": "b46d5b6ac95734c4136a0d1344285ca413e48f145551411d794d69aea9d76df2",
    "formal/Worst133.lean": "a89b5360af7629252eb4f57aaea7a7340d8e25a7e92ba9afa795b5309f072a92",
    "checks/prime/EXCEPTIONS.md": "e826258d613d9c5569c2ed9ec3e519fb5adaede611d833bfda93a3b6a0e7f359",
    "checks/prime/reps.json": "a4a30567bb27b0420a143b1bed4f2c9249ef96bf87f7501dc0951d592b070a83",
    "checks/deletion/comparison/D-replay/comparison.json": "e3a535a0369de609d07ffcd29f66bb05983b7df213c6d22190f986596c5841ec",
    "checks/deletion/comparison/ABC-replay/A-comparison.json": "fb757681db9323fef124662e3eb555fa0a01ababa358a52216f95438cbe0f334",
    "checks/deletion/comparison/ABC-replay/B-comparison.json": "6cee9c9254c0ead412b9294f7fc13349899bde47218de8e4c64565b117c6cca8",
    "checks/deletion/comparison/ABC-replay/C-comparison.json": "dfd23fc8ca188937cc8262e375cff69bbaa886d00723f4675cc4993b5e36c210",
}

def digest(p):
    return sha256(p.read_bytes()).hexdigest()

def pinned_text(name):
    # Universal newline reading keeps Git checkout newline conventions immaterial.
    text=(ROOT/name).read_text(encoding="utf-8")
    assert sha256(text.encode("utf-8")).hexdigest()==PINS[name], f"Evidence digest mismatch: {name}"
    return text

sources={name:pinned_text(name) for name in PINS}
for file,names in {
    "PrimeReflections":("exists_iff","sharp","equality","four_classes","labelled","prime_thresholds"),
    "LiteralAudit":("raw_minimum","raw_four","raw_mass","at71","exception_counts"),
    "ExactContract":("integers","primes","input","output","endpoints"),
}.items():
    declared=set(re.findall(r"^theorem (\w+)\b",sources[f"formal/{file}.lean"],re.M))
    assert set(names)<=declared, file
assert {"LiteralAudit","ExactContract"}<=set(re.findall(r"^import (\w+)$",sources["formal/Edition019.lean"],re.M))
assert len(re.findall(r"^import Scan\d+$",sources["formal/Verified.lean"],re.M))==38
assert "[0, 1, 3, 9, 12]" in sources["formal/FiveData.lean"]

def nums(s):
    return tuple(map(int,re.findall("[0-9]+",s)))

def lean_list(file,name):
    source=sources[f"formal/{file}.lean"]
    match=re.search(rf"^def {name} : [^\n]+ :=\s*(\[)",source,re.M)
    assert match, (file,name)
    start=match.start(1)
    depth=0
    for i,char in enumerate(source[start:],start):
        depth+=(char=="[")-(char=="]")
        if not depth:
            return ast.literal_eval(source[start:i+1])
    raise ValueError(f"Unclosed literal list {file}.{name}")

def reflections(A,p=0):
    return {(2*x-y)%p if p else 2*x-y for x,y in product(A,repeat=2)}

def measure(A,p=0):
    assert len(set(A))==len(A)
    assert all(((2*x-y)%p if p else 2*x-y) not in A for x,y in permutations(A,2))
    return len(reflections(A,p)),tuple(len(reflections(set(A)-{z},p)) for z in A)

def orbit(A,p):
    # All ways to send an ordered pair to 0,1.
    return min(tuple(sorted((x-a)*pow(b-a,-1,p)%p for x in A)) for a,b in permutations(A,2))

# Numerical rows are compared in the PDF. Review the rendered mathematical symbols separately.
logging.getLogger("pypdf").setLevel(logging.ERROR)
pdf=PdfReader(args.pdf)
assert pdf.metadata.title=="Reflections of Six Progression-Free Points in Prime Fields"
assert pdf.metadata.author=="Troy Valiyaparampil"
label = "preprint version" if args.edition in {"2.0.1","2.0.2"} else "version"
if args.edition in {"2.0.5","2.0.6"}:
    assert pdf.metadata.subject == ("Prime-field minima and affine classes of six progression-free points, "
                                    "with a sharp deletion bound for reflection sets.")
    assert all(k in pdf.metadata["/Keywords"] for k in ("prime fields", "11B75", "11B25"))
else:
    assert pdf.metadata.subject==f"Project Lemma 019, {label} {args.edition}, {date}", "Wrong edition or date"
pages=[unicodedata.normalize("NFKC",p.extract_text()) for p in pdf.pages]
assert all(date in p and f"Version {args.edition}" in p and "??" not in p for p in pages), "Running heads or references"
first_page=" ".join(pages[0].split())
assert "Troy Valiyaparampil Independent researcher" in first_page
assert "first exist at the prime 19" in first_page and "the prime 53 onward" in first_page
assert "four integer shapes remain from 71 onward" in first_page
assert "least cutoffs are 48 and 68" in first_page
assert "optimal uniformly over prime fields" in first_page
assert all(not re.search(r"private review draft|provisional|separate review note",p,re.I)
           for p in pages)
body="\n".join(pages)
closing=" ".join(body.split())
for phrase in ("Historical priority remains open.", "The proofs of Theorems 1 and 3 use Lean 4.36.0.",
               f"version {proof_version} release provides the proof archive."):
    assert phrase in closing, phrase
if args.edition in {"2.0.3","2.0.4","2.0.5","2.0.6"}:
    for phrase in ("Contributions. Troy Valiyaparampil", "AI systems in OpenAI Codex"):
        assert phrase in closing, phrase
    assert "Statements and Declarations" not in closing
    if args.edition in {"2.0.4","2.0.5","2.0.6"}:
        assert re.search(r"(?ms)^\s*Verification\b.*?^\s*Contributions\.\s+"
                         r"Troy Valiyaparampil.*?^\s*References\s*$",body), "Closing sections"
else:
    for phrase in ("Contributions and use of AI", "Troy Valiyaparampil initiated and directed Project Lemma",
                   "OpenAI Codex systems developed the arguments", "GPT-6.2 Sol workers contributed",
                   "No external funding was received", "commercially available AI subscription",
                   "The author declares no competing interests.", "Corrections and inquiries are welcome"):
        assert phrase in closing, phrase
links=set()
internal=Counter()
for p in pdf.pages:
    for font in p["/Resources"]["/Font"].values():
        font=font.get_object()
        if "/DescendantFonts" in font:
            font=font["/DescendantFonts"][0].get_object()
        assert any(x in font["/FontDescriptor"] for x in ("/FontFile","/FontFile2","/FontFile3"))
    for link in p.get("/Annots",[]):
        annotation=link.get_object()
        if "/A" not in annotation:
            continue
        action=annotation["/A"]
        if "/URI" in action:
            links.add(str(action["/URI"]))
        else:
            assert action["/D"] in pdf.named_destinations
            internal[action["/D"]]+=1
section_links=sorted(count for target,count in internal.items() if target.startswith("section."))
expected_sections = [1,1,1] if args.edition in {"2.0.5","2.0.6"} else [1,1,2]
assert section_links==expected_sections, section_links
expected_internal={
    "cite.integer":4, "cite.lev":1, "cite.lll":1, "cite.zhangli":1,
    "equation.2.1":2, "equation.2.2":1, "theorem.1":4, "theorem.2":1, "theorem.3":2,
}
if args.edition in {"2.0.5","2.0.6"}:
    expected_internal.update({f"table.{k}":1 for k in range(1,7)})
    expected_internal.update({"figure.1":2, "algorithm.1":2})
    assert len(pages)==7
    for k,page in enumerate((1,2,4,5,5,6),1):
        target=pdf.named_destinations[f"table.{k}"]
        assert pdf.get_destination_page_number(target)==page-1 and f"Table {k}." in pages[page-1]
    assert "(7, 11)" in pages[1] and "Algorithm 1." in pages[5]
    assert "1,723 normalized lists" in closing and "negate all three coordinates" in closing
    assert "Concluding remarks" in pages[-1] and "10.1007/s00493-008-2299-8" in pages[-1]
    assert pages[-1].count(f"https://github.com/troytsv/project-lemma/releases/tag/six-point-reflections-v{args.edition}")==1
if args.edition == "2.0.6":
    # A destination on the correct page can still land below all the data.
    def caption_first(page, k, header):
        lines = [s.strip() for s in page.splitlines() if s.strip()]
        captions = [i for i,s in enumerate(lines) if s.startswith(f"Table {k}. ")]
        return (len(captions) == 1 and captions[0]+1 < len(lines)
                and lines[captions[0]+1].startswith(header))

    headers = ("p 19 23", "distinct projected outputs", "p mp Representatives",
               "p A s(A)", "14 17 26 19 25 0", "Form Six labels Retained lines")
    for k,header in enumerate(headers,1):
        page = pdf.get_destination_page_number(pdf.named_destinations[f"table.{k}"])
        assert caption_first(pages[page], k, header), f"Detached caption for Table {k}"
    assert "minimizing affine classes of admissible six-sets" in first_page
    assert "34, 28, 361, 109 and 133 lists" in closing
assert {target:count for target,count in internal.items() if not target.startswith("section.")}==expected_internal,internal
github="https://github.com/troytsv/project-lemma"
tag=f"six-point-reflections-v{proof_version}"
problem="problems/019-six-point-reflections"
expected_links={
    f"{github}/tree/{tag}/{problem}", f"{github}/releases/tag/{tag}",
    f"{github}/blob/{tag}/{problem}/Statement.lean", f"{github}/blob/{tag}/{problem}/formal/Edition019.lean",
    f"{github}/blob/{tag}/{problem}/GUIDE.md",
    f"{github}/releases/tag/six-point-reflections-v1.0.0", "https://doi.org/10.1007/s00493-008-2299-8",
    "https://arxiv.org/abs/2609.10148v4", "https://arxiv.org/pdf/2609.23343v1#page=4",
}
if args.edition in {"2.0.1","2.0.2"}:
    expected_links.add(f"{github}/issues")
assert links==expected_links, links ^ expected_links

expected=defaultdict(list)
scores={}
for row in sources["checks/prime/EXCEPTIONS.md"].splitlines():
    if re.match(r"^\| \d+",row):
        _,p,idx,m,A,*_=row.split("|")
        expected[int(p)].append(nums(A))
        scores[int(p)]=int(m)
assert len(expected)==12 and sum(map(len,expected.values()))==46
formal_table=re.search(
    r"^theorem Edition019\.exceptional_winner_rows :\s*\((\[[^\]]+\]) : List ℕ\)"
    r"\.map Classification019\.winners =\s*(\[\[\[.*?\]\]\])\s*:= by",
    sources["formal/Edition019.lean"], re.M|re.S)
assert formal_table, "Could not read the edition theorem's literal exceptional rows"
formal_primes,formal_rows=map(ast.literal_eval,formal_table.groups())
assert {p:list(map(tuple,rows)) for p,rows in zip(formal_primes,formal_rows,strict=True)}==expected
stable=expected[53][:4]
assert stable==list(map(tuple,lean_list("Reps019","four")))
for p,rows in json.loads(sources["checks/prime/reps.json"]).items():
    assert list(map(tuple,rows))==expected.get(int(p),stable), p
assert all((", ".join(map(str,A))) in pages[0] for A in stable)
for tag,values in [("mp",list(scores.values())+[26]),("cp",list(map(len,expected.values()))+[4])]:
    assert tuple(values)==nums(next(x for x in pages[0].splitlines() if re.match(tag+r" [0-9]",x)))
assert nums(next(x for x in pages[0].splitlines() if x.startswith("p 19 ")))==(*scores,71)
printed=defaultdict(list)
orbit_page, = [p for p in pages if "Representatives up to invertible affine maps\n" in p]
table=orbit_page.split("Representatives up to invertible affine maps\n")[1].split("Why the thresholds differ.")[0].split("Distinguishing")[0]
for line in table.splitlines():
    if re.match("^[0-9]",line):
        p,m=map(int,line.split()[:2])
        assert scores[p]==m
        if p>=53:
            assert "S1, . . . , S4" in line
            printed[p].extend(stable)
    printed[p].extend(map(nums,re.findall(r"\([0-9, ]+\)",line)))
assert printed==expected
for p,rows in printed.items():
    assert all(measure(A,p)[0]==scores[p] for A in rows)
    assert len({orbit(A,p) for A in rows})==len(rows)
for p,n in ((47,30),(67,32)):
    assert len(reflections(printed[p][0 if p==47 else -1]))==n
assert 5*71*70//2==12425
B=(0,1,3,9,12)
assert measure(B)[0]==21 and 2*7-3==18-7==11
assert {3*b for b in B}|{21}=={3*b for b in stable[0]}

A=(14,17,26,19,25,0)
deletion_page, = [p for p in pages if any(nums(line)==A for line in p.splitlines())]
for p in (37,43):
    rec=nums(next(x for x in deletion_page.splitlines() if x.startswith(str(p)+" ")))
    assert len(rec)==14
    witness=re.search(rf"theorem d{27 if p==37 else 28} :\s+let A : Finset \(ZMod {p}\) := \{{([^}}]+)\}}",
                      sources["formal/DSharp.lean"])
    assert witness and rec[1:7]==nums(witness[1])
    assert measure(rec[1:7],p)==(rec[7],rec[8:])
matrix=[nums(x) for x in deletion_page.splitlines() if re.fullmatch(r"\s*\d+(?:\s+\d+)+\s*",x)]
assert matrix==[A]+[(x,*((2*x-y)%37 for y in A)) for x in A]
assert reflections(A,37)-reflections(A[1:],37)=={2,3,14,23,28,36}
assert (2*0-26)%37==11
altered=[list(row[1:]) for row in matrix[1:]]
altered[0][2]=12
assert len({x for row in altered for x in row})==26
charts={}
for k in "ABC":
    data=json.loads(sources[f"checks/deletion/comparison/ABC-replay/{k}-comparison.json"])
    charts[k]=(data["intersection_count"],data["template_count"],data["maximum_diameter"])
data=json.loads(sources["checks/deletion/comparison/D-replay/comparison.json"])
charts["D"]=(data["line_pair_count"],len(data["lists"]),max(max(row)-min(row) for row in data["lists"]))
candidates=lean_list("Worst133","candidates")
charts["E"]=(sum(map(len,lean_list("CoverE","keys"))),len(candidates),max(max(row)-min(row) for row in candidates))
# The proof uses selected comparisons. These ordered lists are separate from
# the normalized all-lines enumeration printed on page 6.
assert charts=={"A":(68,34,22), "B":(64,28,23), "C":(446,361,46),
                "D":(110,109,41), "E":(138,133,47)}, charts
assert sum(v[1] for v in charts.values())==665
assert "The Lean proof uses a separate selection of 665 ordered lists." in closing
assert "two equal entries together use fewer than four distinct indices" in closing

def labels(form,x,y,d=1):
    """d times the labels at (x/d,y/d), without rounding or division."""
    if form=="A": return (0,d,x,x+d,y,y+2*d)
    if form=="B": return (0,d,x,x+2*d,y,y+2*d)
    if form=="C": return (0,d,x,x+2*d,y,y+4*d)
    if form=="D": return (0,d,4*d,x,x+2*d,y)
    assert form=="E"
    return (0,d,-4*d,x,x+2*d,y)

def outputs(points):
    return [2*a-b for a,b in product(points,repeat=2)]

indices=[{i,j} for i,j in product(range(6),repeat=2)]

def retain(values,strict=True):
    used={}
    for pair,value in zip(indices,values,strict=True):
        seen=used.setdefault(value,set())
        if seen and (seen & pair or strict and (len(pair)==1 or len(seen)==1)):
            return False
        seen.update(pair)
    if len(used)<27:
        return False
    return all(len({v for v,pair in zip(values,indices) if j not in pair})>=22 for j in range(6))

def lines(form,strict=True):
    base=outputs(labels(form,0,0))
    dx=outputs(labels(form,1,0))
    dy=outputs(labels(form,0,1))
    assert len(set(zip(base,dx,dy)))>27
    equations=set()
    for a,b,c,d in permutations(range(6),4):
        i,j=6*a+b,6*c+d
        h=base[j]-base[i]
        u,v=dx[i]-dx[j]+h,dy[i]-dy[j]+h
        assert abs(h)<=24 and max(abs(u),abs(v))<=3
        if u or v:
            g=gcd(u,v,h)*(1 if (u or v)>0 else -1)
            equations.add((u//g,v//g,h//g))
    for u,v,h in sorted(equations):
        # Two evaluations on the same line with the same nonzero denominator.
        def at(t):
            return outputs(labels(form,h-v*t,t*u,u) if u else labels(form,t*v,h,v))
        pairs=list(zip(at(0),at(1)))
        if retain(pairs,strict):
            assert len(set(pairs))>27 or any(
                len({p for p,ij in zip(pairs,indices) if j not in ij})>22 for j in range(6))
            yield u,v,h

def test_points(points,p=0):
    A={a%p if p else a for a in points}
    if len(A)!=6 or len(reflections(A,p))!=27:
        return
    if any(((2*a-b)%p if p else 2*a-b) in A for a,b in permutations(A,2)):
        return
    assert min(len(reflections(A-{z},p)) for z in A)<=21, (points,p)

def all_lines(form):
    for p in (29,31,37,41):
        for x,y in product(range(p),repeat=2):
            test_points(labels(form,x,y),p)
    kept=list(lines(form))
    models=set()
    for (a,b,h),(c,d,k) in combinations(kept,2):
        D,X,Y=a*d-b*c,h*d-b*k,a*k-h*c
        assert 0<gcd(D,X,Y)<=41 and abs(D)<29
        if D==0:
            continue
        if D<0:
            D,X,Y=-D,-X,-Y
        points=labels(form,X,Y,D)
        if not retain(outputs(points)):
            continue
        lo=min(points)
        g=gcd(*(t-lo for t in points))
        assert D%g==0
        models.add(tuple(sorted((t-lo)//g for t in points)))
    for model in models:
        test_points(model)
        for p in range(43,3*max(model)+1):
            if all(p%q for q in range(2,isqrt(p)+1)):
                test_points(model,p)
    return len(kept),len(models),max(map(max,models))

printed_forms={
    "A": ("0,1,x,x+1,y,y+2",(27,22,23)),
    "B": ("0,1,x,x+2,y,y+2",(28,59,27)),
    "C": ("0,1,x,x+2,y,y+4",(65,526,46)),
    "D": ("0,1,4,x,x+2,y",(65,486,42)),
    "E": ("0,1,-4,x,x+2,y",(74,630,50)),
}
# pypdf 7.1.1 can return CMSY's code zero for the minus sign.
rows=[line.replace("\x00","-").replace("−","-") for line in body.splitlines()
      if re.match(r"^[A-E]\s+0,",line)]
assert len(rows)==5, rows
for row,(form,(formula,counts)) in zip(rows,printed_forms.items(),strict=True):
    lhs,*rhs=row.rsplit(maxsplit=3)
    assert "".join(lhs.split())==form+formula and tuple(map(int,rhs))==counts, row
    got=all_lines(form)
    assert got==counts, (form,got,counts)
    print(f"{form}: {got[0]} lines, {got[1]} lists, maximum width {got[2]}.")
assert sum(v[1] for _,v in printed_forms.values())==1723
assert len(list(lines("B",strict=False)))==32, "Shared-index-only control"
print("Printed calculation: 1,723 normalized lists. Formal evidence: 665 ordered lists.")
print("Dropping the diagonal test gives 32 lines in B instead of 28.")

def minus(a,b):
    return tuple(x-y for x,y in zip(a,b))

def det(a,b,c):
    return sum(a[i]*(b[(i+1)%3]*c[(i+2)%3]-b[(i+2)%3]*c[(i+1)%3]) for i in range(3))

def five(P,first):
    U={minus(tuple(2*t for t in a),b) for a,b in product(P,repeat=2)}
    assert len(U)==24
    Q={minus(a,b) for a,b in product(P,repeat=2)}
    assert max(abs(det(a,b,c)) for a,b,c in product(Q,repeat=3))<=3
    L={minus(a,b) for a,b in permutations(U,2) if a[1:]!=b[1:]}
    kept=0
    for r in L:
        i=first if r[first] else 3-first
        def project(f):
            return tuple(r[i]*a-f[i]*b for a,b in zip(f,r))
        B=set(map(project,P))
        if len(B)<5 or any(minus(tuple(2*x for x in a),b) in B for a,b in permutations(B,2)):
            continue
        V=set(map(project,U))
        assert len(V)>=22
        assert max(c[0] for c in V)-min(c[0] for c in V)<=(27 if first==1 else 24)
        kept+=1
    return len(L),kept
O,I,X,Y=(0,0,0),(1,0,0),(0,1,0),(0,0,1)
assert five([O,I,(3,0,0),X,Y],1)==(268,168)
assert five([O,I,X,(2,1,0),Y],2)==(256,154)
print(f"Verified {len(sources)} included formal/data pins and the proof entry points.")
print(f"{len(pages)} pages, embedded fonts, {len(links)} literal external targets and resolved internal destinations.")
print("All 46 representatives, thresholds, affine distinctions, both five-point forms,")
print("lift, two modular sharpness witnesses, 36 printed cells and altered cell passed.")
print("SHA-256",digest(args.pdf))
