"""Read the printed paths with two PDF readers. Python 3.11+, pypdf, pypdfium2."""
from pathlib import Path
import hashlib
import json
import re
import sys
import pypdfium2
from pypdf import PdfReader

if not __debug__:
    raise SystemExit("Run without -O, since this audit uses assertions.")

ROOT = Path(__file__).resolve().parent
PDF = Path(sys.argv[1]) if len(sys.argv) > 1 else ROOT / "paper.pdf"
RELEASE = "https://github.com/troytsv/project-lemma/releases/tag/six-row-zebra-paths-v1.0.2"


def cell(label):
    return ord(label[0]) - ord("A"), int(label[1:])


def path_ok(path, n):
    assert path and len(set(path)) == len(path)
    assert all(0 <= r < 6 and 0 <= j < n for r, j in path)
    assert all((u-r)**2 + (v-j)**2 == 13 for (u, v), (r, j) in zip(path, path[1:]))


def board(text, n):
    visit = {}
    labels = []
    for line in text.splitlines():
        cells = line.split()
        if len(cells) == n+1 and cells[0] in list("ABCDEF") and all(
                token == "·" or token.isdecimal() for token in cells[1:]):
            labels.append(cells[0])
            for col, token in enumerate(cells[1:]):
                if token != "·":
                    assert int(token) not in visit
                    visit[int(token)] = cell(cells[0]+str(col))
    assert labels == list("ABCDEF")
    return [visit[i] for i in range(1, len(visit)+1)]


def read(pages):
    assert all("Project Lemma 024" in p and "13 December 2026" in p and "Version 1.0.2" in p
               for p in pages)
    body = "\n".join(pages)
    assert re.search(r"(?ms)^\s*Verification\b.*?^\s*Contributions\.\s+"
                     r"Troy Valiyaparampil.*?^\s*References\s*$", body), "Closing sections"
    assert "AI systems in OpenAI Codex" in " ".join(body.split())
    assert "Statements and Declarations" not in " ".join(body.split())
    codes_page, = [p for p in pages if "Each entry begins with the width" in p]
    text = codes_page.replace("−", "-")
    moves = [list(map(int, m.split())) for m in re.findall(
        r'(?:row|column)\s+((?:-?\d\s+){7}-?\d)', text)]
    assert len(moves) == 2
    delta = list(zip(*moves))
    assert len(set(delta)) == 8 and all(r*r+c*c == 13 for r, c in delta)
    codes = {}
    for line in text.splitlines()[:-1]:
        m = re.fullmatch(r'\s*(\d+) +([A-F]\d+) +([-0-7]+)\s*', line)
        if m:
            width, start, digits = m.groups()
            assert int(width) == len(codes)+1
            codes[int(width)] = (cell(start), digits.strip("-"))
        elif codes and re.fullmatch(r'[0-7]+', line.strip()):
            start, digits = codes[len(codes)]
            codes[len(codes)] = start, digits+line.strip()
    assert len(codes) == 31
    lengths = [0,1,1,2,5,26,31,36,41,48,56,62,68,74]
    paths = {}
    for n, (start, digits) in codes.items():
        p = [start]
        for d in digits:
            x, y = p[-1]
            u, v = delta[int(d)]
            p.append((x+u, y+v))
        path_ok(p, n)
        assert len(p) == (lengths[n] if n < 14 else 6*n-3-(n%4 == 2)), n
        paths[n] = p
    first_board, = [p for p in pages if "Figure 1." in p]
    assert board(first_board, 14) == paths[14]
    assert paths[14][39:41] == [(2, 5), (4, 2)]
    second_board, = [p for p in pages if "Figure 2." in p]
    assert board(second_board, 20) == paths[20]
    strip_page, = [p for p in pages if "12 inserted columns" in " ".join(p.split())]
    def ends(key):
        line, = [s for s in strip_page.splitlines() if s.startswith(key+" ")]
        return list(map(cell, line.split()[1:]))
    edges = list(zip(ends("L"), ends("R"), strict=True))
    assert len(edges) == 9
    for n in range(20, 32):
        cross = [tuple(sorted((a,b),key=lambda x:x[1])) for a,b in zip(paths[n],paths[n][1:])
                 if (a[1]<10) != (b[1]<10)]
        assert sorted(cross) == sorted(edges)
    routes = {key: {} for key in "abcdefghi"}
    for line in strip_page.splitlines():
        t = line.split()
        if len(t) == 13 and t[0] in list("ABCDEF") and t[1][0].islower():
            for k, label in enumerate(t[1:], 10):
                seq = routes[label[0]]
                idx = int(label[1:])
                assert idx not in seq
                seq[idx] = cell(t[0]+str(k))
    words = [[seq[i] for i in range(1,len(seq)+1)] for seq in routes.values()]
    for (l,r), w in zip(edges,words,strict=True):
        assert w[0] == r and w[-1] == (l[0],l[1]+12)
        path_ok([l]+w+[(r[0],r[1]+12)],25)
    replacements = {}
    for k in (41,79):
        line, = [x for x in body.splitlines() if x.startswith(f"Pattern {k} ")]
        w = list(map(cell,line.split()[2:]))
        path_ok(w,22)
        assert w[0] == words[2][0] and w[-1] == words[2][-1] and set(w) == set(words[2])
        replacements[k] = w
    assert replacements[79] == words[2] != replacements[41]
    return paths,words,replacements


pdf = PdfReader(PDF)
links = {action["/URI"] for page in pdf.pages for ref in page.get("/Annots", [])
         if "/URI" in (action := ref.get_object().get("/A", {}))}
assert RELEASE in links, "Missing exact release link"
pdfium = pypdfium2.PdfDocument(PDF)
a = read([p.extract_text() for p in pdf.pages])
b = read([p.get_textpage().get_text_range() for p in pdfium])
assert a == b
paths,words,replacements = a
data = json.loads((ROOT.parent/'paths/witnesses.json').read_bytes())
assert paths == {int(k):list(map(tuple,v)) for k,v in data['seeds'].items()}
assert words == [list(map(tuple,path)) for path in data['strips']]
# Compare the upper panel's coloured line segments in local PDF coordinates
# with the numbered grid and the endpoints of the cut edge after insertion.
route_page, = [p for p in pdf.pages if "12 inserted columns" in " ".join(p.extract_text().split())]
content = route_page.get_contents().get_data()
segments = re.findall(rb"RG\s+(\d+) (\d+) m (\d+) (\d+) l S", content)
route = [cell("A9"), *words[0], cell("C24")]
centres = [(11 + 22*(c-9), 66 - 12*r) for r, c in route]
assert [tuple(map(int, s)) for s in segments] == [a+b for a, b in zip(centres, centres[1:])]
print("All seven jumps in route a agree with the strip and both old-board endpoints.")
variants = json.loads((ROOT.parent/'paths/alternatives.json').read_bytes())
for i,path in replacements.items():
    assert path == [(r,c+10) for r,c in variants[i-1][2]]
print("Both readers recovered 31 paths,",sum(map(len,paths.values())),
      "visits, both numbered boards, all nine routes and both versions of route c.")
print(hashlib.sha256(PDF.read_bytes()).hexdigest())
