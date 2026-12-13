"""Offline checks for the editorial series and tagged manuscript downloads."""
from hashlib import sha256
import json
from pathlib import Path
import sys
import unittest
from unittest.mock import patch

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "tools/skills/project-lemma-publication/scripts"))
import paper_pages as papers


class SeriesTest(unittest.TestCase):
    def test_edition_links_and_evidence(self):
        series = json.loads((ROOT / "editions/series.json").read_bytes())
        self.assertEqual({row["number"] for row in series.values()}, {f"{i:03}" for i in range(1, 23)})
        for tag, row in series.items():
            with self.subTest(tag=tag):
                number = row["number"]
                predecessor = row["predecessor"]
                summary = "A $P$ example."
                self.assertEqual(papers.release_claim(tag, summary), papers.release_claim(predecessor, summary))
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
                     patch.object(papers, "series_entry", side_effect=lambda repo, name: fixture if name == tag else None), \
                     patch.object(papers, "main_receipt", side_effect=AssertionError), \
                     patch.object(papers, "referee_receipt", side_effect=AssertionError):
                    pages = papers.build_paper(ROOT, entry, release)
                html = pages[ROOT / f"docs/papers/{number}/index.html"].decode()
                for link in (row["primary_url"], row["proof_url"], "blob/main/editions/README.md",
                             f'blob/{tag}/{row["folder"]}/PUBLICATION.md', f"{predecessor}.pdf"):
                    self.assertIn(link, html)
                self.assertIn("without a new Lean run", html)
                self.assertNotIn("Tagged proof-module audit", html)
                if number == "002":
                    self.assertIn("v2.0.0 supplemental receipt", html)
                    self.assertIn('href="proof-map.pdf"', html)
                if number == "019":
                    self.assertIn("six-point-reflections-v1.0.1.pdf", html)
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
