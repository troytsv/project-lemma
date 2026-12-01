"""Offline controls for public-only version selection and scoped page replacement."""
import sys
import unittest
from pathlib import Path
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "skills/project-lemma-publication/scripts"))
import public_pages as pages


class LandingPagesTest(unittest.TestCase):
    def test_public_versions_and_dates(self):
        def record(tag, date, **flags):
            return dict({"tag_name": tag, "published_at": date, "draft": False, "prerelease": False}, **flags)

        old = record("alpha-v1.9.0", "2026-12-01")
        current = record("alpha-v1.10.0", "2026-10-01")
        latest = record("beta-v1.0.0", "2026-11-01")
        draft = record("alpha-v2.0.0", None, draft=True)
        preview = record("beta-v2.0.0", "2026-12-01", prerelease=True)
        self.assertEqual(pages.latest_versions([draft, old, preview, current, latest]), [latest, current])

    def test_draft_and_other_page_content_survive(self):
        old = "header\n" + pages.START + "\nold\n" + pages.END + "\nreview draft"
        new = pages.replace_block(old, "published")
        self.assertEqual(new, old.replace("\nold\n", "\npublished\n"))
        self.assertEqual(pages.replace_block(new, "published"), new)
        with self.assertRaises(ValueError):
            pages.replace_block(new + pages.START, "broken")

    def test_current_release_requires_a_real_uploaded_pdf(self):
        row = "| [017 · Example](017-example/README.md) | A & B | Public preprint |"
        release = {"tag_name": "example-v1.0.0", "assets": []}
        with patch("public_pages.subprocess.check_output", return_value=row), patch("public_pages.subprocess.run"):
            with self.assertRaisesRegex(ValueError, "PDF missing"):
                pages.catalogue(".", release)
            pdf = pages.PUBLIC + "/releases/download/example-v1.0.0/example-v1.0.0.pdf"
            release["assets"] = [{"state": "uploaded", "browser_download_url": pdf}]
            markdown, html = pages.blocks([pages.catalogue(".", release)])
            self.assertIn(pdf, markdown)
            self.assertIn("A &amp; B", html)
            self.assertIn("/tree/example-v1.0.0/problems/017-example/formal", html)

    def test_promoted_draft_must_leave_the_drafts_section(self):
        html = '<article id="problem-002">Public</article><section><article id="problem-002">Draft</article></section>'
        with self.assertRaisesRegex(ValueError, "Duplicate problem-002"):
            pages.ProblemAnchors().feed(html)


if __name__ == "__main__":
    unittest.main()
