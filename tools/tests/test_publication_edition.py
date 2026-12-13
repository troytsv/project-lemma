"""Reader-facing version and internal markers, independent of a PDF engine."""
from pathlib import Path
import sys
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "skills/project-lemma-publication/scripts"))
from check_edition import TEMPLATE, inspect, series_source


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


if __name__ == "__main__":
    unittest.main()
