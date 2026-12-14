"""Reader-facing version and internal markers, independent of a PDF engine."""
from pathlib import Path
import sys
import unittest
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "skills/project-lemma-publication/scripts"))
from check_edition import TEMPLATE, compact_pdf, compact_source, inspect, main, release_url, series_source


CREDIT = r"\paragraph{Contributions.} OpenAI Codex wrote the proof."
BIB = r"\bibliography{references}"
VISIBLE = "Contributions. OpenAI Codex wrote the proof.\nReferences\n[1] A source."
TAG = "example-v1.0.0"


class EditionTest(unittest.TestCase):
    def test_layout_and_paper_identity(self):
        tex = TEMPLATE.read_text(encoding="utf-8").replace("PAPER_NUMBER", "016")
        tex = tex.replace(r"\DraftField{Day Month Year}", "12 December 2026")
        self.assertEqual(series_source(tex, "016", "1.0.0"),
                         "Project Lemma 016 12 December 2026 · Version 1.0.0")
        for sample in (tex.replace("hmargin=1in", "hmargin=.9in"),
                       tex.replace("016", "017"), tex.replace("1.0.0", "1.0.1"),
                       tex.replace(r"\maketitle", r"\manualtitle"), tex.replace("2026", "today")):
            with self.assertRaises(ValueError):
                series_source(sample, "016", "1.0.0")

    def test_unrelated_citation_and_ai_credit(self):
        for heading in ("Version 1.0.2", "PROJECT LEMMA 021 PREPRINT 1.0.2"):
            self.assertEqual(inspect([heading, "AI drafted the paper. See version 1.0.1."],
                                     {"Title": "An integer bound"}, "1.0.2"), [])

    def test_separate_locations(self):
        for status in ("Private editorial draft based on version 1.0.1",
                       "DO NOT\nCIRCULATE", "DRAFT", "For Review Only", "TODO"):
            pages = ["Version 1.0.1", "A proof\n" + status]
            with self.subTest(status=status):
                self.assertTrue(inspect(pages, {}, "1.0.1"))
                self.assertTrue(inspect(pages[:1], {"Subject": status}, "1.0.1"))

    def test_edition_cannot_be_supplied_by_a_reference(self):
        for v in ("", "Version 1.0.10", "version 1.0.1-rc1", "version 1.0.2"):
            self.assertTrue(inspect([v+"\nAbstract\nChanged since version 1.0.1."], {}, "1.0.1"))
        self.assertTrue(inspect(["Version 1.0.1"], {"Title": "Version 1.0.0"}, "1.0.1"))
        self.assertTrue(inspect(["Version 1.0.1", ""], {}, "1.0.1"))

    def test_compact_source(self):
        for refs in (BIB, r"\begin{thebibliography}{1}"):
            compact_source(
                "% " + CREDIT + "\n" + CREDIT + "\n\n"
                r"\paragraph{Acknowledgments.} Research was supported by Grant 123. "
                "The author holds shares in a company that licenses the software.\n" + refs
            )
        for damaged in (
            BIB + "\n" + CREDIT,
            CREDIT + "\n" + CREDIT + "\n" + BIB,
            CREDIT.replace(r"\paragraph", r"\section*") + "\n" + BIB,
            CREDIT.replace("OpenAI Codex", "AI") + "\n" + BIB,
            CREDIT.replace(" OpenAI Codex wrote the proof.", "") + "\n\n"
            "OpenAI Codex appears elsewhere.\n" + BIB,
            r"\section*{Statements and Declarations}" + "\n" + CREDIT + "\n" + BIB,
            CREDIT + "\n" + r"\paragraph{Funding.} No funding was received." + "\n" + BIB,
        ):
            with self.subTest(source=damaged), self.assertRaises(ValueError):
                compact_source(damaged)

    def test_compact_pdf(self):
        url = release_url(TAG, "1.0.0")
        self.assertEqual(compact_pdf([VISIBLE], {url}, url), [])
        self.assertEqual(compact_pdf([VISIBLE.replace("References", "Bibliography")], {url}, url), [])
        self.assertTrue(compact_pdf([VISIBLE + "\n" + url], set(), url))
        self.assertTrue(compact_pdf([VISIBLE], {url.replace(TAG, "other-v1.0.0")}, url))
        self.assertTrue(compact_pdf([VISIBLE], {url + "/download"}, url))
        for damaged in (
            VISIBLE.replace("Contributions. ", "Contributions.\n"),
            VISIBLE.replace("OpenAI Codex", "AI"),
            VISIBLE.replace("References", "References\nContributions. Claude reviewed the proof."),
            "References\n" + VISIBLE,
            "Statements and Declarations\n" + VISIBLE,
            "Correspondence. Send corrections here.\n" + VISIBLE,
        ):
            with self.subTest(page=damaged):
                self.assertTrue(compact_pdf([damaged], {url}, url))

    def test_tag_must_match_version(self):
        for tag in ("example-v1.0.1", TAG + "-rc1", TAG + "#anchor", "../" + TAG):
            with self.subTest(tag=tag), self.assertRaises(ValueError):
                release_url(tag, "1.0.0")

    def test_cli_requires_both_series_fields(self):
        for extra in (["--series", "016"], ["--release-tag", TAG]):
            with self.subTest(extra=extra), patch.object(
                sys, "argv", ["check_edition.py", "missing.pdf", "--version", "1.0.0", *extra]
            ), patch("sys.stderr"):
                with self.assertRaises(SystemExit) as failure:
                    main()
                self.assertEqual(failure.exception.code, 2)


if __name__ == "__main__":
    unittest.main()
