"""Read the actual edition twice. Check the examples, tables, symbols and link targets."""
from collections import Counter
from itertools import combinations
from pathlib import Path
import re
import unicodedata

from pypdf import PdfReader
import pypdfium2 as pdfium

HERE = Path(__file__).resolve().parent
PAPER = HERE / "paper.pdf"
TITLE = "Reflections and Erasures for Seven Progression-Free Integers"
RELEASE = "https://github.com/troytsv/project-lemma/releases/tag/"
TAG = "seven-point-reflections-v1.0.0"


def compact(s):
    return "".join(unicodedata.normalize("NFKC", s).split())


def check_pdf(reader):
    meta = reader.metadata
    assert meta.title == TITLE and meta.author == "Troy Valiyaparampil"
    assert "Stanley sequences" in meta["/Keywords"] and "MSC 11B75" in meta["/Keywords"]
    links = []
    for page in reader.pages:
        for ref in page.get("/Annots", []):
            a = ref.get_object()["/A"]
            if a["/S"] == "/URI":
                links.append(a["/URI"])
            else:
                assert a["/S"] == "/GoTo"
                target = reader.named_destinations[a["/D"]]
                assert reader.get_destination_page_number(target) in range(8)
    assert len(links) == len(set(links)) == 11
    assert set(links) == {
        RELEASE + TAG, RELEASE + "six-point-reflections-v1.0.0",
        "https://oeis.org/A262347/a262347.txt", "https://www-math.mit.edu/~rstan/papers/od.pdf",
        "https://hexagonmath.org/pdf/2612.04557v1", "https://arxiv.org/abs/1502.06013",
        "https://arxiv.org/abs/1403.0934", "https://doi.org/10.1112/jlms/s1-11.4.261",
        "https://doi.org/10.1016/j.disc.2015.10.017", "https://doi.org/10.4064/aa129-4-5",
        "https://doi.org/10.1080/00927872.2016.1152476",
    }


def reflections(A):
    return {2*x - y for x in A for y in A}


def profile(A):
    assert len(A) == len(set(A)) == 7 and sorted(A) == list(A)
    assert not any(2*x - y in A for x in A for y in A if x != y)
    return [len(reflections(set(A) - {z})) for z in A]


def numeric_rows(page, sizes):
    rows = [[int(x) for x in line.split()] for line in page.splitlines()
            if re.fullmatch(r"\s*\d+(?:\s+\d+){5,}\s*", line)]
    assert list(map(len, rows)) == sizes
    return rows


def check_minima(text):
    for name, last in [("P", 20), ("Q", 19)]:
        labels = re.search(name + r"=\{([\d,]+)\}", text[0])[1]
        A = list(map(int, labels.split(",")))
        assert name + labels.replace(",", "") in text[0]
        assert len(reflections(A)) == 33 and A[-2:] == [10, 12]
        assert A[-1] - A[-2] == 2*(A[1] - A[0])
        assert (len(reflections(A[:-1])), len(reflections(A[:-2]))) == (27, last)
        assert f"33→27→{last}" in text[0]
        hist = Counter(len(reflections(B)) for B in combinations(A, 5))
        assert min(hist) == last and max(hist) == 23
        table = [*profile(A), *(hist[k] for k in range(19, 24))]
        assert name + "".join(map(str, table)) in text[1]
        if name == "P":
            assert min(table[:7]) == 27
            assert reflections(A) == set(range(-12, 25)) - {-11, -5, 13, 22}
            assert reflections(A) - reflections(set(A) - {1}) == {-8, -7, 1, 7, 19, 23}
            assert "−8,−7,1,7,19,23" in text[1]
        else:
            assert min(table[:7]) == 26
    assert "a≥27andb≥20" in text[1] and "f(A)≤s(A)−7" in text[0]
    B = [0, 3, 4, 10, 12, 13, 18]
    assert "{0,3,4,10,12,13,18}" in text[1] and len(reflections(B)) == 35
    assert ",".join(map(str, profile(B))) in text[1] and profile(B)[::6] == [30, 30]


def check_singleton(page):
    rows = page.split("decomposition")[-1].strip().splitlines()
    assert len(rows) == 5
    for line in rows[:4]:
        groups = re.fullmatch(r"((?:\d+,\s*){5}\d+)\s+(.+)", line.strip())
        C = list(map(int, groups[1].split(",")))
        assert len(set(C)) == 6 and len(reflections(C)) == 26
        assert all(x + z != 2*y for x, y, z in combinations(C, 3))
        odds = {w for w in reflections(C) if w % 2 and all(w-c in reflections(C) for c in C)}
        shown = []
        if groups[2] != "none":
            for entry in compact(groups[2]).split(","):
                w, x, y = map(int, re.fullmatch(r"(\d+)=(\d+)\+(\d+)", entry).groups())
                assert x in C and y in C and x < y and w == x+y
                shown.append(w)
        assert sorted(odds) == shown


def check_shapes(page):
    counts = Counter()
    rows = (HERE.parent / "checks" / "shapes.txt").read_text(encoding="ascii").splitlines()
    assert len(rows) == 138
    for row in rows:
        s, *data = map(int, row.split())
        A, results = data[:7], data[7:]
        assert len(reflections(A)) == s and profile(A) == results
        counts[s, min(results)] += 1
    actual = numeric_rows(page, [6]*4)
    assert [r[0] for r in actual] == [33, 34, 35, 36]
    for s, *line in actual:
        assert [counts[s, f] for f in range(26, 30)] == line[:-1]
        assert sum(line[:-1]) == line[-1]
    assert sum(r[-1] for r in actual) == 138


def check_bounds(page, text):
    witnesses = {}
    for row in numeric_rows(page, [18]*5 + [9]):
        for i in range(0, len(row), 9):
            s, f, *A = row[i:i+9]
            assert s not in witnesses and len(reflections(A)) == s and min(profile(A)) == f
            witnesses[s] = f
            if s == 38:
                assert ",".join(map(str, profile(A))) in text[6]
                assert reflections(A) - reflections(set(A) - {9}) == {2*x - 9 for x in A} | {10}
    assert 38 in witnesses and 49 in witnesses
    ranges = []
    for f in range(27, 37):
        inputs = [m for m in range(33, 50) if max(v for s, v in witnesses.items() if s <= m) == f]
        lo, hi = min(inputs), max(inputs)
        assert inputs == list(range(lo, hi+1))
        for m in inputs:
            assert f == (30 if m == 38 else min(max(27, m-7), (105+3*m)//7, 36))
        ranges.append("49+" if lo == 49 else str(lo) if lo == hi else f"{lo}–{hi}")
    assert "m" + "".join(ranges) + "G(m)" + "".join(map(str, range(27, 37))) in text[1]


def validate(pages):
    text = list(map(compact, pages))
    assert len(pages) == 8 and all(s.endswith(str(i)) for i, s in enumerate(text, 1))
    assert all("ProjectLemma02821December2026·Version1.0.0" in s for s in text)
    assert compact(TITLE) in text[0]
    cff = (HERE.parent / "CITATION.cff").read_text(encoding="utf-8")
    abstract = re.search('^abstract: "(.+)"$', cff, flags=re.M)[1]
    assert "Abstract" + compact(abstract) + "Keywords" in text[0]
    assert "2a−b:a,b∈A" in text[0] and "Stanleysequences" in text[0]
    all_text = "".join(text)
    assert not any(ord(c) < 32 or c == "�" for c in all_text)
    assert [all_text.count(c) for c in "−≤≥→±∑⌊⌋"] == [62, 16, 23, 6, 1, 3, 3, 3]
    check_minima(text)
    check_singleton(pages[2])
    assert "2x−u=2y−v⇐⇒v−u=2(y−x)" in text[3]
    assert "46,45,41" in text[4] and "b=9a" in text[4] and "2v±w" in text[4]
    check_shapes(pages[4])
    assert "j∈{0,1,2,4}" in text[5] and "10≤2m2D+6+E" in text[6]
    check_bounds(pages[6], text)
    assert RELEASE + TAG in text[7]
    assert "noclassificationofseven-pointminimamoduloprimes" in text[7]
    return text


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O")
    reader = PdfReader(PAPER)
    check_pdf(reader)
    first = validate([p.extract_text() for p in reader.pages])
    with pdfium.PdfDocument(PAPER) as pdf:
        second = validate([p.get_textpage().get_text_bounded() for p in pdf])
    assert first == second
    print("Both readers agree after NFKC and space removal. Checked eight pages, Figure 1,")
    print("five tables, 138 profiles, 11 examples, signs, metadata and link targets.")
