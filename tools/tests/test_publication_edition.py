"""Reader-facing edition checks, with an optional PDF integration test."""
import io
from pathlib import Path
import sys
from tempfile import TemporaryDirectory
import unittest
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "skills/project-lemma-publication/scripts"))
from check_edition import (
    TEMPLATE, compact_pdf, compact_source, inspect, main, release_url, series_metadata, series_pdf,
    presentation_pdf, presentation_source, series_source,
)


CREDIT = r"\paragraph{Contributions.} OpenAI Codex wrote the proof."
BIB = r"\bibliography{references}"
VERIFY = r"\section*{Verification}" + "\nLean checked the proof.\n"
VISIBLE_VERIFY = "Verification\nLean checked the proof.\n"
VISIBLE_END = "Contributions. OpenAI Codex wrote the proof.\nReferences\n[1] A source."
VISIBLE = VISIBLE_VERIFY + VISIBLE_END
TAG = "example-v1.0.0"


class EditionTest(unittest.TestCase):
    def test_presentation_sections_and_displays(self):
        body = (r"\page{Related work}" + r"\label{tab:cost}Table~\ref{tab:cost}."
                + r"\paragraph{Concluding remarks.}" + VERIFY + CREDIT + BIB)
        presentation_source(body)
        for cut in (r"\ref{tab:cost}", r"\page{Related work}", r"\paragraph{Concluding remarks.}"):
            with self.subTest(cut=cut), self.assertRaises(ValueError):
                presentation_source(body.replace(cut, ""))

    def test_printed_release_address(self):
        url = release_url(TAG, "1.0.0")
        opening = "Related work\nConcluding remarks\n"
        visible = opening + VISIBLE_VERIFY + url + "\n" + VISIBLE_END
        self.assertFalse(presentation_pdf([visible.replace("/tag/", "/tag/\n")], url))
        for broken in (visible.replace(url, "source archive"), visible.replace(url, url + "1"),
                       visible.replace("Related work", ""), visible + "\n" + url,
                       opening + url + "\n" + VISIBLE, visible + "\n[2] Author. Title. DOI."):
            with self.subTest(broken=broken):
                self.assertTrue(presentation_pdf([broken], url))

    def test_series_metadata(self):
        cover = ("A Four-\nPoint Bound\nTroy Valiyaparampil\nIndependent researcher\nAbstract\n"
                 "A bound.\nKeywords finite sets, graphs\nMathematics Subject Classification (2020) 05C38")
        fields = dict(Title="A Four-Point Bound", Author="Troy Valiyaparampil",
                      Subject="Bounds for finite graphs", Keywords="finite sets, graphs")
        self.assertEqual(series_metadata(fields, cover), [])
        self.assertEqual(series_metadata(dict(fields, Title="A Four‑Point Bound",
                                              Keywords="graphs, finite sets, walks, MSC 05C38"), cover), [])
        for variant in (dict(fields, Subject="Draft subject"),
                        dict(fields, Keywords="graphs, finite sets, MSC 05C39"),
                        dict(fields, Keywords="graphs")):
            self.assertTrue(series_metadata(variant, cover))
        for key, value in (("Title", "A Four-Point"), ("Author", "Troy"), ("Subject", " \t"),
                           ("Keywords", "other paper"), ("Title", "A Four-Po\ufffdnt Bound")):
            with self.subTest(key=key):
                issues = series_metadata({**fields, key: value}, cover)
                self.assertTrue(any(key in issue for issue in issues))

    def test_embedded_metadata(self):
        try:
            import pypdf
            import pypdfium2
        except ImportError:
            self.skipTest("PDF integration needs pypdf and pypdfium2")
        # Exercise the actual PDFium reader on in-memory copies only.
        fixture = Path(__file__).resolve().parents[2] / "docs/papers/026/paper.pdf"
        with pypdfium2.PdfDocument(fixture) as doc:
            header = doc[0].get_textpage().get_text_bounded().splitlines()[0]
        writer = pypdf.PdfWriter(clone_from=fixture)
        for keywords in ("Chomp, numerical semigroups, poset games, finite automata", ""):
            writer.add_metadata({"/Keywords": keywords})
            buf = io.BytesIO()
            writer.write(buf)
            issues = series_pdf(buf.getvalue(), header)
            if keywords:
                self.assertEqual(issues, [])
            else:
                self.assertTrue(any("Keywords" in issue for issue in issues))

    def test_layout_and_paper_identity(self):
        tex = TEMPLATE.read_text(encoding="utf-8").replace("PAPER_NUMBER", "016")
        tex = tex.replace(r"\DraftField{Day Month Year}", "12 December 2026")
        self.assertEqual(series_source(tex, "016", "1.0.0"),
                         "Project Lemma 016 12 December 2026 · Version 1.0.0")
        for sample in (tex.replace("hmargin=1in", "hmargin=.9in"),
                       tex.replace(r"\newtheorem{lemma}[theorem]", r"\newtheorem{lemma}"),
                       tex.replace("016", "017"), tex.replace("1.0.0", "1.0.1"),
                       tex.replace(r"\maketitle", r"\manualtitle"), tex.replace("2026", "today")):
            with self.assertRaises(ValueError):
                series_source(sample, "016", "1.0.0")

    def test_series_bibliography(self):
        tex = TEMPLATE.read_text(encoding="utf-8").replace("PAPER_NUMBER", "016")
        tex = tex.replace(r"\DraftField{Day Month Year}", "13 December 2026")
        tex = tex.split(r"\begin{document}")[0] + r"\begin{document}\maketitle\begin{abstract}" + (
            r"A bound.\end{abstract}\PLsubjects{Keywords}{MSC}" + "\n" + VERIFY + CREDIT + "\n")
        series_source(tex + r"\PLreferences" + BIB, "016", "1.0.0", TAG)
        for refs in (BIB, BIB + r"\PLreferences", r"\PLreferences\PLreferences" + BIB):
            with self.assertRaisesRegex(ValueError, "PLreferences"):
                series_source(tex + refs, "016", "1.0.0", TAG)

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
                VERIFY + "% " + CREDIT + "\n" + CREDIT + "\n\n"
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
                compact_source(VERIFY + damaged)

    def test_verification_source(self):
        ending = CREDIT + "\n" + BIB
        brief = r"\paragraph{Verification.} Lean checked the proof."
        compact_source(brief + "\n" + ending)
        for damaged in (
            VERIFY + brief,
            VERIFY + r"\appendix\section{Data}",
            VERIFY + r"\section{Another result}",
            r"\section{Verification}",
            r"\appendix\section{Verification}",
            r"\paragraph{Verification details.}",
            r"\section*{Proof and Verification}",
            "% " + VERIFY,
            VERIFY + r"\begin{document}",
            "Verification appears in this sentence.",
        ):
            with self.subTest(source=damaged), self.assertRaisesRegex(ValueError, "Verification"):
                compact_source(damaged + "\n" + ending)
        with self.assertRaisesRegex(ValueError, "Verification"):
            compact_source(CREDIT + "\n\n" + VERIFY + BIB)

        with TemporaryDirectory() as directory:
            paper_dir = Path(directory)
            (paper_dir / "record.tex").write_text(brief + "\n", encoding="utf-8")
            compact_source(r"\input{record}" + "\n" + ending, paper_dir)
            with self.assertRaisesRegex(ValueError, "Verification"):
                compact_source("% " + r"\input{record}" + "\n" + ending, paper_dir)
            with self.assertRaisesRegex(ValueError, "Verification"):
                compact_source(CREDIT + "\n\n" + r"\input{record.tex}" + "\n" + BIB, paper_dir)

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

    def test_verification_pdf(self):
        url = release_url(TAG, "1.0.0")
        self.assertEqual(compact_pdf(["Verification. Lean checked it.", VISIBLE_END], {url}, url), [])
        self.assertEqual(compact_pdf(["Verification\r\n", "Lean checked it.\r\n" + VISIBLE_END],
                                     {url}, url), [])
        for leading in ("", VISIBLE_VERIFY + "Verification", "9 Verification", "A Verification", "A.1 Verification",
                        "The Verification section follows.", "Verification happened earlier."):
            with self.subTest(heading=leading):
                issues = compact_pdf([leading + "\n" + VISIBLE_END], {url}, url)
                self.assertTrue(any("Verification" in issue for issue in issues))
        wrong_order = VISIBLE_END.replace("References", "Verification\nReferences")
        issues = compact_pdf([wrong_order], {url}, url)
        self.assertTrue(any("Verification" in issue for issue in issues))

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
