"""Read the published claims, board, counts and destinations from the PDF alone."""
from hashlib import sha256
from pathlib import Path
import re
import sys
import unicodedata

from pypdf import PdfReader
import pypdfium2 as pdfium


TITLE = "A Counterexample to the Interval Chomp Conjecture"
AUTHOR = "Troy Valiyaparampil"
COLUMNS = range(24, 35)
GRID = [[q, *(39 * q + j for j in COLUMNS)] for q in range(13, 8, -1)]
# k, fixed suffix, new records through closure, child, parent.
COUNTS = """1 923 0 474 43
2 21 913 6, 0 1 092 72
3 31 927 235, 0 658 21
4 24 394 27, 1, 0 917 74
5 35 793 0 751 25
6 26 684 218, 62, 0 644 6
7 2 805 21, 10, 0 401 12
8 9 182 3, 0 1 373 61
9 63 596 0 1 440 72
10 35 559 501, 305, 142, 3, 0 685 5"""

PASSAGES = [
    [TITLE, AUTHOR, "Whoever takes zero loses.", "Conjecture 8.1",
     "Theorem 1. For every odd a ≥ 39, the move 11a − 8 wins Chomp on S(a, 6).",
     "a = 2N + 39"],
    ["The five gaps", "2 + [i − j ≤ 5] j < i", "1 + [j − i ≥ a − 5] j > i",
     "421 and 84", "157 − 84 = 73"],
    ["Positions as words", "the last five letters are positive",
     "hj ≤ hi + 1 if j − i ≤ a − 6", "hi ≤ hj + 2 if j − i ≥ 6",
     "1 ≤ q ≤ k + 2, q < Hi, q > 1 or i ≤ a − 6"],
    ["A certificate for losing positions", "every legal move gives",
     "41 tables per k", "a = 39 + 2n", "circuit through state 176",
     "28,523 rows of four integers", "certificate.gz"],
    ["Testing all moves in one pass", "twelve sets per row", "w = max(0, 5 − i)",
     "F3(B4) ∪ F2(B5)"],
    ["Closing the repeated pair", "rightmost zero", "prepending zero sets the distance",
     "give the same answers on every visit", "F = L15 ◦ L16",
     "F distributes over unions", "for every row q and every d"],
    ["The finite calculation", "The final zero in each row records closure",
     "python -B reverse.py", "before comparing the counts",
     "Proof of Theorem 1.", "replies39.txt",
     "420 possible positive replies to 421", "421 and 389 there are 382 legal choices",
     "Exactly fourteen", "356, 358, . . . , 380 and 383", "k = 9, state 1, letter 0"],
    ["75 row checks", "JournalSix.verified",
     "Lean 4.36.0", "Contributions. Troy Valiyaparampil", "AI systems in OpenAI Codex",
     "Google Gemini", "References",
     "Galván Martín", "Universidad de La Laguna", "10.5802/alco.16"],
]


def require(ok, message):
    if not ok:
        raise ValueError(message)


def compact(text):
    return "".join(text.split())


def between(text, before, after):
    _, start, rest = text.partition(before)
    body, end, _ = rest.partition(after)
    require(start and end, f"missing boundaries {before!r}, {after!r}")
    return body.strip()


def verify_text(pages):
    pages = [unicodedata.normalize("NFKC", text).replace("\r", "") for text in pages]
    for i, page in enumerate(pages, 1):
        for phrase in ["Project Lemma 026", "14 December 2026", "Version 1.0.3"]:
            require(compact(phrase) in compact(page), f"page {i} missing {phrase!r}")
        require(not re.search(r"\b(draft|placeholder|todo|fixme|tbd|private|proof copy)\b"
                              r"|\?\?|\[citation needed\]", page, re.I), f"page {i} placeholder")

    body = "\n".join(pages)
    flattened = compact(body)
    for passages in PASSAGES:
        for phrase in passages:
            require(compact(phrase) in flattened, f"missing {phrase!r}")
    require(re.search(r"(?ms)^\s*Verification\b.*?^\s*Contributions\.\s+"
                      r"Troy Valiyaparampil.*?^\s*References\s*$", body), "closing sections")
    require("StatementsandDeclarations" not in flattened, "old declaration heading")

    first_figure, = [page for page in pages if "Figure 1." in page]
    block = between(first_figure, "Row ", "Figure 1.")
    rows = [[int(n) for n in line.split()] for line in block.splitlines() if line.strip()]
    require(rows == [list(COLUMNS), *GRID], "Figure 1 labels")

    # Both readers flatten exponents and may place arrows before or after a state.
    second_figure, = [page for page in pages if "Figure 2." in page]
    cycle = between(second_figure, "following computation.", "Figure 2.")
    require(cycle.count("→") == 2 and cycle.count("↑") == cycle.count("↓") == 1,
            "Figure 2 arrows")
    numbers = cycle.split("tables")[0].replace("→", "")
    require(numbers.split()[:4] == ["1", "171", "176", "1"], "Figure 2 states")
    require("".join(numbers.split()[4:]) == "215" + "21135017", "Figure 2 labels")
    require("tables0–14tables17–40" in compact(cycle)
            and "2(table15)2(table16)" in compact(cycle), "Figure 2 stages")

    table_page, = [page for page in pages if "Child Parent" in page]
    table = between(table_page, "Child Parent", "Table 1.")
    lines = [" ".join(line.split()) for line in table.splitlines() if line.strip()]
    require(lines == COUNTS.splitlines(), "Table 1 saturation counts")


def verify_colors(page):
    # Sample the background 3 points to the left of each number at 144 dpi.
    # Determine the expected class by deleting the translate of 421.
    image = page.render(scale=2)
    text = page.get_textpage()
    for q, *row in GRID:
        for value in row:
            d = value - 421
            if d == 0:
                rgb = (170, 57, 38)  # played
            elif 39 <= d <= 72 or d >= 78:
                rgb = (241, 244, 245)  # removed
            elif q == 12:
                rgb = (24, 91, 97)  # five higher survivors
            else:
                rgb = (205, 232, 222)
            index, _ = text.search(str(value)).get_next()
            left, bottom, _, top = text.get_charbox(index)
            x, y = int(2 * (left - 3)), image.height - 1 - int(bottom + top)
            offset = image.stride * y + image.n_channels * x
            actual = image.buffer[offset:offset + 3][::-1]  # BGR
            require(all(abs(a - b) <= 2 for a, b in zip(actual, rgb, strict=True)),
                    f"Figure 1 cell {value} color {actual}")


def verify_links(reader):
    repo = "https://github.com/troytsv/project-lemma"
    tag = "interval-chomp-counterexample-v1.0.3"
    root = f"{tag}/problems/026-interval-chomp-counterexample"
    checks = f"{repo}/tree/{root}/checks"
    files = f"{repo}/blob/{root}"
    expected = {
        checks, f"{files}/checks/replies39.txt",
        f"{files}/formal/SpecSix.lean", f"{files}/formal/VERIFICATION.md",
        f"{repo}/releases/tag/{tag}",
        "https://doi.org/10.1007/s00009-023-02550-8",
        "https://doi.org/10.5802/alco.16",
        "https://riull.ull.es/xmlui/handle/915/47709",
        "https://arxiv.org/abs/2608.13273v2",
        f"{repo}/releases/tag/interval-semigroup-chomp-v1.0.2",
    }
    external, internal = set(), set()
    names = reader.named_destinations
    for i, page in enumerate(reader.pages):
        for ref in page.get("/Annots", []):
            action = ref.get_object()["/A"]
            if action["/S"] == "/URI":
                external.add((i, action["/URI"]))
            else:
                require(action["/S"] == "/GoTo", "unexpected action")
                target = action["/D"]
                require(target in names and reader.get_destination_page_number(names[target])
                        in range(len(reader.pages)), f"unresolved link {target}")
                internal.add(target)
    urls = {url for _, url in external}
    require(urls == expected, f"changed links {urls ^ expected}")
    require(sum(url == checks for _, url in external) == 2, "missing repeated checks link")
    require({"theorem.1", "cite.gmk", "cite.ideals", "cite.galvan", "cite.liang",
             "cite.five", "equation.2.1", "equation.3.2", "equation.4.4",
             "equation.4.5", "equation.6.6"} <= internal, "missing internal links")
    print(len(external), "external page/URL pairs and", len(internal), "internal destinations")


def main(path):
    reader = PdfReader(path)
    require((reader.metadata.title, reader.metadata.author) == (TITLE, AUTHOR), "metadata")
    pages = [page.extract_text() for page in reader.pages]
    verify_text(pages)
    verify_links(reader)
    with pdfium.PdfDocument(path) as document:
        verify_text([page.get_textpage().get_text_bounded() for page in document])
        index, = [i for i, page in enumerate(pages) if "Figure 1." in page]
        verify_colors(document[index])
    print(f"Both readers verified {len(pages)} pages, 55 grid labels, the cycle and ten count rows.")
    print("PDFium verified 55 cell colors. SHA256", sha256(path.read_bytes()).hexdigest())


if __name__ == "__main__":
    main(Path(sys.argv[1]) if len(sys.argv) > 1 else Path(__file__).with_name("paper.pdf"))
