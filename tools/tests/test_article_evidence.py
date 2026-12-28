"""Recover the hypotheses, data and proof links through a reader other than the generator."""
from html.parser import HTMLParser
from pathlib import Path
import json
import sys
import unittest

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "tools/skills/project-lemma-publication/scripts"))
from paper_pages import reading_feature

DOCS = ROOT / "docs"
EDITIONS = json.loads((DOCS / "catalogue.json").read_bytes())["papers"]


class Evidence(HTMLParser):
    """Read only the text and links of each named claim."""
    def __init__(self, source):
        super().__init__()
        self.blocks = {}
        self.current = None
        self.feed(source)
        self.close()

    def handle_starttag(self, tag, attrs):
        fields = dict(attrs)
        if tag == "sup":
            self.handle_data("^")
        if "data-contract" in fields:
            key = fields["data-contract"]
            if self.current or key in self.blocks:
                raise ValueError("ambiguous claim")
            self.current = tag, key
            self.blocks[key] = ([], [])
        if self.current and tag == "a":
            self.blocks[self.current[1]][1].append(fields["href"])

    def handle_endtag(self, tag):
        if self.current and tag == self.current[0]:
            self.current = None
            return
        if tag in ("td", "th", "p", "h3"):
            self.handle_data(" ")

    def handle_data(self, data):
        if self.current:
            self.blocks[self.current[1]][0].append(data)

    def claim(self, key):
        words, links = self.blocks[key]
        return " ".join("".join(words).split()), links


class ArticleEvidence(unittest.TestCase):
    def feature(self, number, tag):
        text = reading_feature(tag)
        self.assertTrue(text)
        if EDITIONS[number]["tag"] == tag:
            self.assertIn(text, (DOCS / "papers" / number / "index.html").read_text("utf-8"))
        return text

    def test_fifteen_blocks_keep_the_two_dependency_contracts_separate(self):
        old = self.feature("022", "fifteen-block-coverings-v1.0.4")
        self.assertIn('href="paper.pdf#page=2"', old)
        self.assertIn('href="../031/#abstract"', old)
        self.assertIn("≥ 27", old)
        edition = EDITIONS["031"]
        self.assertEqual(edition["tag"], "fifteen-block-maxima-v" + edition["version"])
        for tag, end in (("fifteen-block-maxima-v1.0.0", 66), ("fifteen-block-maxima-v1.0.1", 69)):
            with self.subTest(tag=tag):
                self.check_maxima(tag, end)

    def check_maxima(self, tag, end):
        feature = self.feature("031", tag)
        for anchor in ("scope", "main-result", "small-capacities"):
            self.assertEqual(feature.count(f'id="{anchor}"'), 1)
        self.assertIn('href="../022/#abstract"', feature)
        repo = "https://github.com/troytsv/project-lemma"
        proof = f"{repo}/blob/{tag}/problems/031-fifteen-block-maxima/formal/Spectrum78.lean"
        page = Evidence(feature)
        main, links = page.claim("thirteen-up")
        self.assertIn("k ≥ 13", main)
        self.assertIn("except at 26", main)
        self.assertIn("26 87 86 87 86 27 90 90 90 90", main)
        self.assertEqual(links, [proof + "#L38-L40"])
        smaller, links = page.claim("small-inputs")
        self.assertIn("2 to 12", smaller)
        self.assertIn("at 3, 6 and 12", smaller)
        self.assertIn("at 7", smaller)
        self.assertEqual(links, [f"{repo}/releases/tag/cover-40-12-2-v2.0.4",
                                 f"{repo}/releases/tag/cover-23-7-2-v1.0.0",
                                 f"{proof}#L44-L{end}"])

    def test_scope_and_worked_predecessor(self):
        page = self.feature("016", "petersen-gap-conjecture-v1.0.5")
        self.assertIn("petersen-gap-step-four-v1.0.5.pdf#page=2", page)
        self.assertIn("(22, 4)", page)
        self.assertIn("ABAB</i>³", page)
        if EDITIONS["013"]["tag"] == "simple-three-design-v6.0.5":
            self.assertIn("does not decide whether such a design exists",
                          (DOCS / "papers/013/index.html").read_text("utf-8"))

    def test_equal_cells_and_the_large_prime_cutoff(self):
        edition = EDITIONS["032"]
        self.assertEqual(edition["tag"], "nut-graphs-order-17n-v" + edition["version"])
        for tag, table, cutoff in (("nut-graphs-order-17n-v1.0.0", 4, 2),
                                   ("nut-graphs-order-17n-v1.0.1", 4, 2)):
            with self.subTest(tag=tag):
                feature = self.feature("032", tag)
                if tag == "nut-graphs-order-17n-v1.0.1":
                    self.assertIn(f'data-edition="{tag}"', feature)
                for anchor in ("assumptions", "equal-cells", "arbitrary-actions"):
                    self.assertEqual(feature.count(f'id="{anchor}"'), 1)
                self.check_degree_bounds(Evidence(feature), table, cutoff)

    def check_degree_bounds(self, page, table, cutoff):
        self.assertEqual(set(page.blocks), {"least-cell-degree", "arbitrary-actions"})
        cells, links = page.claim("least-cell-degree")
        self.assertIn("17 equal cells", cells)
        self.assertIn("p > 17 the degree minimum", cells)
        self.assertIn("group permuting the cells", cells)
        self.assertIn("two vertex orbits and three edge orbits", cells)
        self.assertIn("At p = 19 the minimum is 18.", cells)
        self.assertIn("323-vertex example", cells)
        self.assertIn("steps 1, 7 and 11 modulo 19.", cells)
        self.assertEqual(links, [f"paper.pdf#page={table}", "nut-graph-323.g6"])
        general, links = page.claim("arbitrary-actions")
        self.assertIn("Without a cell assumption", general)
        self.assertIn("p > 17 with p > 2(2D + 1)^17,", general)
        self.assertIn("no such conclusion at 19 for D = 18.", general)
        self.assertEqual(links, [f"paper.pdf#page={cutoff}"])

    def test_graph6_against_table_two_not_just_a_file_digest(self):
        data = (DOCS / "papers/032/nut-graph-323.g6").read_bytes().strip()
        self.assertEqual(data[:4], b"~?DB")
        self.assertTrue(all(63 <= x <= 126 for x in data[4:]))
        bits = iter((x - 63) >> shift & 1 for x in data[4:] for shift in reversed(range(6)))
        actual = {(i, j) for j in range(323) for i in range(j) if next(bits)}
        self.assertEqual(list(bits), [0] * (-(323 * 322 // 2) % 6))
        expected = set()
        for i in range(19):
            # The left clique and all cross edges keep the index fixed.
            for a in range(9):
                for b in range(a + 1, 17):
                    expected.add((19 * a + i, 19 * b + i))
            # The crown omits the matching between corresponding labels.
            for a in range(9, 13):
                for b in range(13, 17):
                    if b - a != 4:
                        for step in (1, 7, 11):
                            expected.add((19 * a + i, 19 * b + (i + step) % 19))
        self.assertEqual(len(expected), 2736)
        self.assertEqual(actual, expected)
