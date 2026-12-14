"""Offline BibTeX controls independent of the generated site."""
from pathlib import Path
import sys
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "skills/project-lemma-publication/scripts"))
from paper_bibtex import bibtex


class PaperBibtexTest(unittest.TestCase):
    def test_numbered_edition(self):
        url = "https://github.com/troytsv/project-lemma/releases/tag/mills-14-v1.0.3"
        title = "The First Mills Number on Fourteen Vertices: The q = 3 Case of Füredi's Conjecture"
        entry = bibtex("001", title, ["Troy Valiyaparampil"], "2026-12-14", "1.0.3", url)
        self.assertEqual(entry, """@techreport{projectlemma001v1.0.3,
  author = {Troy Valiyaparampil},
  title = {{The First Mills Number on Fourteen Vertices: The q = 3 Case of Füredi's Conjecture}},
  institution = {Project Lemma},
  type = {Paper},
  number = {001},
  year = {2026},
  date = {2026-12-14},
  version = {1.0.3},
  note = {Version 1.0.3},
  url = {https://github.com/troytsv/project-lemma/releases/tag/mills-14-v1.0.3}
}
""")

    def test_plain_metadata_and_verbatim_url(self):
        title = r"100% of {x_y} & #2: $5, A\B ~ q^2"
        url = "https://example.org/a_b?x=1&y=2"
        entry = bibtex("002", title, ["Zoë O'Neil", "A. M. Lu_Wei"], "2025-02-01", "2.0.0", url)
        self.assertIn(r"author = {Zoë O'Neil and A. M. Lu\_Wei}", entry)
        self.assertIn(r"title = {{100\% of \textbraceleft{}x\_y\textbraceright{} \& \#2: "
                      r"\$5, A\textbackslash{}B \textasciitilde{} q\textasciicircum{}2}}", entry)
        self.assertIn("url = {" + url + "}", entry)
