"""Offline checks for the editorial series and tagged manuscript downloads."""
from hashlib import sha256
import json
from html import escape
from pathlib import Path
import sys
import tempfile
import unittest
from unittest.mock import patch

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "tools/skills/project-lemma-publication/scripts"))
import paper_pages as papers
import public_pages as catalogue


class SeriesTest(unittest.TestCase):
    def test_claim_chain_uses_the_requested_checkout(self):
        first = "two-row-latin-imbalance-v3.0.1"
        second = "two-row-latin-imbalance-v3.0.80"
        tag = "two-row-latin-imbalance-v3.0.81"
        rows = {tag: {"predecessor": second}, second: {"predecessor": first}}
        with tempfile.TemporaryDirectory() as temp:
            repo = Path(temp)
            register = repo / "editions/series.json"
            register.parent.mkdir()
            register.write_text(json.dumps(rows), encoding="utf-8")
            entry = ("011", "Example", "Different summary", "3.0.81", "#pdf", "#formal",
                     f"{papers.PUBLIC}/releases/tag/{tag}")
            _, home = catalogue.blocks([entry], repo=repo)
            self.assertIn("divisible by 48", home)
            self.assertNotIn("Different summary", home)
            for prior in (tag, second, "mills-14-v1.0.0"):
                with self.subTest(prior=prior), self.assertRaises(ValueError):
                    rows[second]["predecessor"] = prior
                    register.write_text(json.dumps(rows), encoding="utf-8")
                    catalogue.blocks([entry], repo=repo)

    def test_edition_links_and_evidence(self):
        series = json.loads((ROOT / "editions/series.json").read_bytes())
        history = json.loads((ROOT / "docs/verification/history.json").read_bytes())["editions"]
        expected = {row["tag"]: (row["number"], row["proof_revision"]) for row in history
                    if row["release_commit"] != row["proof_revision"]}
        self.assertTrue(expected)
        self.assertEqual({tag: (row["number"], row["proof_revision"]) for tag, row in series.items()},
                         expected)
        for tag, row in series.items():
            with self.subTest(tag=tag):
                number = row["number"]
                predecessor = row["predecessor"]
                summary = "A $P$ example."
                claim = papers.release_claim(predecessor, summary)
                self.assertEqual(papers.release_claim(tag, summary), claim)
                self.assertEqual(papers.reading_note(tag), papers.reading_note(predecessor))
                url = f"{papers.PUBLIC}/releases/download/{tag}/{tag}.pdf"
                release = dict(tag_name=tag, published_at="2026-12-13T12:00:00Z",
                               assets=[dict(state="uploaded", browser_download_url=url,
                                            digest="sha256:" + row["pdf_sha256"])])
                entry = (number, row["title"], summary, row["version"], url,
                         f'{papers.PUBLIC}/tree/{tag}/{row["folder"]}/formal',
                         f"{papers.PUBLIC}/releases/tag/{tag}")
                pdf = b"%PDF-sample"
                fixture = dict(row, pdf_sha256=sha256(pdf).hexdigest())
                release["assets"][0]["digest"] = "sha256:" + fixture["pdf_sha256"]
                cff = f'title: "{row["title"]}"\nauthors:\n  - family-names: Example\n    given-names: Alice\n'

                def git(repo, cmd, *args):
                    if cmd == "rev-parse":
                        return b"f" * 40
                    if cmd == "show" and args[0].endswith(("/paths/walkthrough.html", "/paths/choices.html")):
                        self.assertTrue(args[0].startswith("f" * 40 + ":" + row["folder"] + "/paths/"))
                        return b"Tagged example"
                    if cmd == "ls-tree":
                        return b"README.md\nPRIORITY.md\nPUBLICATION.md\nStatement.lean\npaper/paper.tex\n"
                    self.assertEqual(cmd, "show")
                    self.assertTrue(args[0].startswith(f"refs/tags/{tag}:"))
                    if args[0].endswith(":editions/series.json"):
                        return json.dumps({tag: fixture}).encode()
                    if args[0].endswith("/paper.tex"):
                        return rb"\begin{abstract}Example.\end{abstract}"
                    if args[0].endswith("/paper.pdf"):
                        return pdf
                    if args[0].endswith("/CITATION.cff"):
                        return cff.encode()
                    return (repo / args[0].split(":", 1)[1]).read_bytes()

                with patch.object(papers, "git", side_effect=git), \
                     patch.object(papers, "series_entry", side_effect=lambda repo, name: fixture if name == tag else series.get(name)), \
                     patch.object(papers, "main_receipt", side_effect=AssertionError), \
                     patch.object(papers, "referee_receipt", side_effect=AssertionError):
                    pages = papers.build_paper(ROOT, entry, release)
                html = pages[ROOT / f"docs/papers/{number}/index.html"].decode()
                self.assertIn(f'<meta name="description" content="{escape(claim)}">', html)
                for link in (row["primary_url"], row["proof_url"], "blob/main/editions/README.md",
                             f'blob/{tag}/{row["folder"]}/PUBLICATION.md',
                             f'/releases/download/{predecessor}/{predecessor}.pdf'):
                    self.assertIn(link, html)
                self.assertIn("This release reused the earlier proof build.", html)
                self.assertNotIn("without a new Lean run", html)
                self.assertNotIn("Tagged proof-module audit", html)
                if number == "002":
                    self.assertIn("v2.0.0 supplemental receipt", html)
                    self.assertIn('href="proof-map.pdf"', html)
                if number == "019":
                    self.assertIn("six-point-reflections-v1.0.1.pdf", html)
                if number in {"024", "025"}:
                    example = "walkthrough.html" if number == "024" else "choices.html"
                    self.assertIn(f'href="{example}"', html)
                    self.assertEqual(pages[ROOT / f"docs/papers/{number}/{example}"], b"Tagged example")
                    related = "009" if number == "024" else "024"
                    self.assertIn(f'href="../{related}/"', html)
                if number in {"005", "026"}:
                    other = "005" if number == "026" else "026"
                    self.assertIn(f'href="../{other}/"', html)
                with patch.object(papers, "git", side_effect=git), self.assertRaisesRegex(ValueError, "Series record"):
                    papers.build_paper(ROOT, entry, release)

    def test_full_record_is_immutable(self):
        frozen = (ROOT / "editions/series.json").read_bytes()
        tag, record = next((t, r) for t, r in json.loads(frozen).items() if r["number"] == "002")
        for field, value in (("contracts", 1), ("proof_revision", "0" * 40),
                             ("primary_url", "https://github.com/troytsv/project-lemma/actions/runs/46578930653"),
                             ("inventory_sha256", "1" * 64), ("predecessor", tag), (None, None)):
            altered = dict(record, **{field: value}) if field else None
            self.assertNotEqual(altered, record)
            with self.subTest(field=field), patch.object(papers, "git", return_value=frozen), \
                    patch.object(papers, "series_entry", return_value=altered), \
                    self.assertRaisesRegex(ValueError, "Series record"):
                papers.validated_edition(ROOT, tag)

    def test_source_preserves_files(self):
        prefix = "refs/tags/example-v1.0.0:problems/001-example"
        bodies = {"paper/z.tex": b"last\r\n", "paper/a.bib": b"first"}
        with patch.object(papers, "git", side_effect=lambda repo, cmd, spec: bodies[spec.removeprefix(prefix + "/")]):
            source = papers.manuscript_source(ROOT, prefix, {*bodies, "paper/paper.tex", "other.tex",
                                                            "paper/output.pdf"}, b"body\r\n\r\n")
        self.assertEqual(source, b"===== paper.tex =====\nbody\r\n\r\n\n\n===== a.bib =====\nfirst"
                                 b"\n\n===== z.tex =====\nlast\r\n\n\n===== End of source =====\n")
