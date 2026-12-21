"""Read the actual PDF in two engines. Reconstruct the printed examples without Lean."""
from itertools import combinations
import json
from pathlib import Path
import re
import sys
from unicodedata import normalize

import pypdf
import pypdfium2 as pdfium

ROOT = Path(__file__).resolve().parent.parent
TITLE = "Covering All Pairs of 23 Points with Seven-Element Sets"
REPO = "https://github.com/troytsv/project-lemma"
TAG = "cover-23-7-2-v1.0.0"
RELEASE = f"{REPO}/releases/tag/{TAG}"
LABELS = range(15)


def check(ok, reason):
    if not ok:
        raise ValueError(reason)


def numbers(s):
    return [int(x) for x in re.findall(r"[0-9]+", s)]


def pairs(blocks):
    return {q for block in blocks for q in combinations(sorted(block), 2)}


def constructions(page):
    lines = [numbers(line) for line in page.splitlines() if re.fullmatch(r"\d+(\s+\d+){7,}", line)]
    check([line[0] for line in lines] == list(range(1, 17)), "Table 1 indices")
    check([len(line) for line in lines] == [15]*13 + [8]*3, "Table 1 row widths")
    archive = json.loads((ROOT / "checks/blocks.json").read_bytes())
    for n, blocks in [(22, [r[1:8] for r in lines[:13]]), (23, [r[-7:] for r in lines])]:
        check(blocks == archive[f"C({n},7,2)"], "archived construction")
        check(all(len(set(row)) == 7 for row in blocks), "seven points in each block")
        check(len(set(map(tuple, blocks))) == len(blocks), "distinct blocks")
        check(pairs(blocks) == set(combinations(range(1, n+1), 2)), "incomplete pair coverage")
    b = [row[-7:] for row in lines]
    check([i+1 for i, row in enumerate(b) if 23 in row] == [3, 7, 9, 11, 14], "point 23")
    missing = [pairs(b) - pairs(b[:i] + b[i+1:]) for i in range(16)]
    check(min(map(len, missing)) == 5 and missing[10] == {(4, j) for j in (5, 9, 13, 19, 23)},
          "single deletions")
    m = set(b[10]) | set(b[13])
    check(sorted(m) == [4, 5, 9, 13, 14, 15, 19, 23] and
          pairs([m] + b[:10] + b[11:13] + b[14:]) == pairs(b), "eight-place merger")


def exceptions(page):
    # Some readers insert a space after the kerned T in the caption.
    table = re.search(r"Misses Steps\n(.*?)\nT\s*able 4\.", page, re.S)
    check(table is not None, "Table 4 boundaries")
    lines = table[1].strip().splitlines()
    check(len(lines) == 8, "Table 4 rows")
    prices = [json.loads(line) for line in (ROOT / "checks/prices.jsonl").read_bytes().splitlines()]
    for i, index in enumerate([3, 36, 68, 471]):
        f, *cols, holes, steps = numbers(lines[2*i])
        n, masks, deletions, _ = prices[index]
        check((f, cols, steps) == (n, masks, len(deletions)), "Table 4 low layout")
        low = [{j for j, c in enumerate(cols) if c >> k & 1} for k in range(f)]
        words = lines[2*i+1].split()
        check(all(re.fullmatch("[0-9a-e]+", w) and list(w) == sorted(set(w)) for w in words),
              "Table 4 block indices")
        high = [{int(c, 16) for c in word} for word in words]
        rows = low + high
        check(len(rows) == 23 and all(len(x) == 4 for x in low) and all(len(x) >= 5 for x in high),
              "Table 4 row sizes")
        check(all(sum(j in row for row in rows) == 7 for j in LABELS), "Table 4 loads")
        gaps = [(a, b) for a, b in combinations(range(23), 2) if not rows[a] & rows[b]]
        check(len(gaps) == holes == [28, 32, 19, 27][i] and min(gaps)[0] >= f, "Table 4 misses")
        if not i:
            worked = cols, low, high[0], high[8]
    return worked


def worked_example(page4, page5, data):
    cols, low, u, x = data
    b = [7 - c.bit_count() for c in cols]
    check(", ".join(map(str, cols)) in page4 and "bj " + " ".join(map(str, b)) in page5, "codes and vacancies")
    # Enumerate rows directly from the printed low memberships.
    good = [set(z) for z in combinations(LABELS, 5)
            if all(1 <= len(set(z) & row) <= sum(b[j] for j in row) - 12 for row in low)]
    check(len(good) == 53 and u in good and x in good and not u & x, "disjoint candidates")
    options = sorted((z for z in good if 0 in z), key=lambda z: sum(2**j for j in z))
    branch = re.findall(r"\{[0-9, ]+\}", page4.split("One branch.", 1)[1])
    check(len(options) == 4 and list(map(numbers, branch)) == list(map(sorted, options)), "pivot choices")
    y = options[0]
    check(x == options[1] == {0, 2, 7, 9, 13} and y == {0, 2, 7, 8, 11}, "deletion order")
    one = [z for z in good if x & z]
    check(len(one) == 44 and all(z & {7, 9, 14} for z in one)
          and sum(b[j] - (j in x) for j in [7, 9, 14]) == 8, "X")
    two = [z for z in good if z != x and y & z]
    c = [2 if j == 0 else -3 if j == 14 else -1 if j in (7, 8, 11) else 0 for j in LABELS]
    check(len(two) == 41 and y in two and all(1 + sum(c[j] for j in z) <= 0 for z in two)
          and 12 + sum(c[j]*(b[j] - (j in y)) for j in LABELS) == 3, "Y")
    rest = [z for z in good if z != x and z != y]
    check(len(rest) == 51 and all(z & {4, 10, 12, 14} for z in rest)
          and sum(b[j] for j in [4, 10, 12, 14]) == 10, "last price")
    return low[0], u, x


def verify_claims(page):
    # The same answer occurs twice. Either occurrence could be changed in isolation.
    citation = (ROOT / "CITATION.cff").read_text(encoding="utf-8")
    abstract, = re.findall(r"^abstract: (.+)$", citation, re.M)
    stated = json.loads(abstract)
    check("We prove that fifteen cannot suffice, so C(23,7,2)=16." in stated, "abstract in citation")
    expected = "Abstract " + stated + " Keywords"
    check(expected.replace(" ", "") in page, "page 1: abstract")
    theorem = ("Theorem 1. No fifteen subsets of a 23-element set, each of size at most seven, "
               "cover all pairs. In particular, C(23, 7, 2) = 16.")
    corollary = ("Corollary 2. We have C(22, 7, 2) = 13 and N13(7) = N14(7) = N15(7) = 22. "
                 "Fourteen blocks of size seven and one of size eight suffice on 23 points.")
    check(theorem.replace(" ", "") in page, "page 1: Theorem 1")
    check(corollary.replace(" ", "") in page, "page 1: Corollary 2")


def verify_text(pages):
    check(len(pages) == 7, "page count")
    pages = [normalize("NFKC", s).replace("\r", "") for s in pages]
    for k, text in enumerate(pages, 1):
        check("Project Lemma 027" in text and "21 December 2026" in text and "Version 1.0.0" in text,
              f"edition on page {k}")
        check(not re.search(r"[\0-\x08\ufffd]", text), f"text encoding on page {k}")
    compact = [" ".join(s.split()) for s in pages]
    verify_claims(compact[0].replace(" ", ""))
    phrases = [
        (1, TITLE), (2, "a Todorov construction"),
        (3, "105 = 15 · 7 ≥ 4f + 5(23 − f), f ≥ 10."), (3, "24 − 22 = 2"),
        (4, "5 ≤ |X| ≤ f − 5, 1 ≤ |X ∩ R| ≤ 1 + ∑j∈R bj − h"),
        (5, "T = ha + ∑j bj cj"), (5, "excludes 564 layouts"),
        (7, "proved range k ≥ 27."),
        (3, "Layouts 1 1 3 11 36 141 472 1169 1683 1219 459 93 15 1 0"),
        (4, "10 459 4975 35318 0 11 93 1910 7507 0 12 15 1662 3698 0 13 1 1638 703 0 Total 568 10185 47226 0"),
        (4, "17, 10, 8 and 3 calls"), (5, "19 ≥ 22"), (5, "T − p(Y ) = 3"), (6, "11, 18, 23, 4 starts"),
        (7, "--direct"), (7, RELEASE), (7, "OpenAI Codex"), (7, "5,304 nodes"), (7, "42,438 extensions"),
    ]
    for k, phrase in phrases:
        check(phrase.replace(" ", "") in compact[k-1].replace(" ", ""), f"page {k}: {phrase}")
    constructions(pages[1])
    return worked_example(compact[3], compact[4], exceptions(pages[5]))


def figure(page, rows):
    # Locate columns by their printed labels. Sample the centre and two sides of each cell.
    t = page.get_textpage()
    heading = "j " + " ".join(map(str, LABELS))
    start, _ = t.search(heading, match_case=True).get_next()
    first, _ = t.search("R\r\nU\r\nX", match_case=True).get_next()
    img = page.render(scale=3)
    def rgb(x, y):
        i = (img.height - 1 - int(3*y))*img.stride + int(3*x)*img.n_channels
        return tuple(img.buffer[i:i+3][::-1])
    white, sea, clay, black = (255,)*3, (24, 91, 97), (170, 57, 38), (0,)*3
    patterns = [(black, black, black), (sea, white, sea), (clay, clay, clay)]
    for j, token in enumerate(re.finditer(r"\d+", heading)):
        x = (t.get_charbox(start+token.start())[0] + t.get_charbox(start+token.end()-1)[2])/2
        for k, row in enumerate(rows):
            _, bottom, _, top = t.get_charbox(first + 3*k)
            y = (bottom+top)/2 - (1.75 if k == 2 else 0)
            want = patterns[k] if j in row else (white,)*3
            for dx, color in zip([-2.2, 0, 2.2], want):
                value = rgb(x+dx, y)
                check(all(abs(v-c) <= 3 for v, c in zip(value, color, strict=True)),
                      f"Figure 1 row {k}, label {j}, offset {dx}: {value} vs {color}")


def links(reader):
    root = f"{REPO}/blob/{TAG}/problems/027-cover-23-7-2"
    expected = {f"{root}/{path}" for path in ("README.md", "Statement.lean", "checks/verify.py", "formal/replay.py")}
    expected.update([RELEASE,
        "https://www.coveringrepository.com/systems.aspx?k=7&m=2&t=2",
        "https://arxiv.org/abs/2610.31696v1", "https://doi.org/10.5281/zenodo.24119701",
        "https://arxiv.org/pdf/math/9502238v1", "https://dmgordon.org/papers/hcd.pdf",
        "https://arxiv.org/pdf/1409.0485v3",
        f"{REPO}/releases/tag/fifteen-block-coverings-v1.0.4",
        f"{REPO}/releases/tag/fourteen-block-deficits-v5.0.4"])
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
                check(key in names and reader.get_destination_page_number(names[key]) in range(7), f"bad link {key}")
                internal.add(key)
    check(external == expected, f"external targets changed: {external ^ expected}")
    for k in ("table.1", "table.2", "table.3", "table.4", "figure.1", "algorithm.1", "algorithm.2",
              "theorem.1", "corollary.2", "equation.1", "equation.2", "equation.3"):
        check(k in internal, f"uncited {k}")
    check(len([k for k in internal if k.startswith("cite.")]) == 8, "references")


def main(pdf):
    r = pypdf.PdfReader(pdf)
    check(r.metadata.title == TITLE and r.metadata.author == "Troy Valiyaparampil", "title or author")
    marks = verify_text([p.extract_text() for p in r.pages])
    links(r)
    with pdfium.PdfDocument(pdf) as doc:
        check(verify_text([p.get_textpage().get_text_bounded() for p in doc]) == marks, "reader disagreement")
        figure(doc[4], marks)
    print("Both readers verified the abstract, theorem, corollary, blocks, four partial coverings, worked example, counts and edition.")
    print("Matched Figure 1 to its labels in the rendered PDF and checked all link targets.")


if __name__ == "__main__":
    main(Path(sys.argv[1]) if len(sys.argv) == 2 else Path(__file__).with_name("paper.pdf"))
