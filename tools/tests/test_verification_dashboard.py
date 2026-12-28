"""Offline checks of the dashboard's release and later evidence."""
from copy import deepcopy
from itertools import combinations
from pathlib import Path
import sys
import unittest

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "tools/skills/project-lemma-publication/scripts"))
import verification_dashboard as board


def paper():
    run = board.PUBLIC + "/actions/runs/10/attempts/1"
    jobs = [dict(id=20, name="Clean Lean build and theorem audits", conclusion="success")]
    return dict(number="901", title="Test paper", tag="example-v1.0.1", basis="earlier-proof",
                release_commit="a" * 40, proof_revision="b" * 40, pins={"lean": {"pin": "lean:v4"}},
                links=dict(verification=run, release="release", statement="statement",
                           pdf="https://example.org/edition.pdf"),
                contracts=dict(url="inventory", claims=[dict(theorem="Example.bound", id="exact", type="n < 2")]),
                records=dict(run_id=10, attempt=1, proof_workflow_result=None),
                hosted=dict(url=run, run_id=10, attempt=1, conclusion="success",
                            workflow_commit="b" * 40, jobs=jobs), evidence=dict(
                    sources=[], scope="A bound.", outside="Examples.", build="Compiled.", kernel="Lean.",
                    build_kind="fresh", kernel_kind="lean", controls_kind="unknown", control_count=None,
                    review_kinds=[], controls="No test reported.", review="No separate review recorded."))


EXTRA = dict(
    review=dict(date="2026-12-27", model="Model <AI>", pages=12, summary="Compared A & B."),
    controls=dict(date="2026-12-28", count=4, tested_tag="example-v1.0.0", summary="Four changes rejected.",
                  url="https://example.org/tests?a=1&b=2"),
    palomar=dict(status="preflight", count=1, summary="Adapted bound only.",
                 url="https://example.org/report", proof_url="https://example.org/source"),
)


class ReaderTests(unittest.TestCase):
    def test_passed_run_requires_the_pinned_attempt_and_proof_jobs(self):
        item = paper()
        item.update(release_commit=item["proof_revision"], basis="same-commit")
        row = board.line(item)
        self.assertIn("Passed<small>Clean build · At release</small>", row.split("</summary>", 1)[0])
        self.assertIn('href="' + item["hosted"]["url"] + '">Passed run · 1 job', row)
        job, = item["hosted"]["jobs"]
        for change in (dict(conclusion="failure"), dict(attempt=2), dict(url="stale"),
                       dict(jobs=[]), dict(jobs=[dict(job, name="Manuscript")]),
                       dict(jobs=[job, dict(id=21, name="Other", conclusion="cancelled")])):
            with self.subTest(change=change), self.assertRaises(ValueError):
                board.line(dict(item, hosted=dict(item["hosted"], **change)))

        item["links"]["verification"] = board.PUBLIC + "/actions/runs/9/attempts/1"
        with self.assertRaises(ValueError):
            board.line(item)

    def test_supplemental_success_identifies_the_exact_proof(self):
        item = paper()
        item["number"] = "002"
        item["links"]["verification"] = board.PUBLIC + "/actions/runs/10"
        item["evidence"]["build_kind"] = "supplemental"
        item["evidence"]["build"] = "The original run failed."
        job, = item["hosted"]["jobs"]
        job["name"] = "Clean Lean build and end-to-end theorem gate"
        item["hosted"]["workflow_commit"] = "c" * 40
        passed = dict(run_id=10, workflow_head="c" * 40, conclusion="success", job_ids={job["name"]: 20})
        result = dict(proof_revision=item["proof_revision"], supplemental=passed)
        item["records"].update(attempt=None, proof_workflow_result=result)
        summary, details = board.line(item).split("</summary>", 1)
        self.assertIn("Passed<small>Supplemental · Earlier proof</small>", summary)
        self.assertNotIn("failed", summary)
        self.assertIn("failed", details)
        result["proof_revision"] = item["release_commit"]
        with self.assertRaises(ValueError):
            board.line(item)

    def test_combinations_and_filters(self):
        for size in range(4):
            for keys in combinations(EXTRA, size):
                with self.subTest(keys=keys):
                    item = paper()
                    if keys:
                        item["supplement"] = {k: EXTRA[k] for k in keys}
                    saved = deepcopy(item)
                    row = board.line(item)
                    summary = row.split("</summary>", 1)[0]
                    self.assertEqual(item, saved)
                    self.assertEqual('data-tests="observed"' in row, "controls" in keys)
                    self.assertEqual('data-review="external-ai"' in row, "review" in keys)
                    self.assertEqual('data-kernel="second-selected"' in row, "palomar" in keys)
                    self.assertIn('data-reuse="yes"', row)
                    self.assertIn("1 statement<small>Lean kernel", summary)
                    self.assertIn("Passed<small>Clean build · Earlier proof</small>", summary)
                    self.assertEqual("No test reported." in row, "controls" not in keys)
                    self.assertNotIn("No separate review recorded.", row)
                    self.assertIn("receipts/example-v1.0.1.json", row)
                    self.assertIn("<pre>n &lt; 2</pre>", row)
                    for field, text in (("review", "Cross-model AI review"), ("controls", "4 type tests"),
                                        ("palomar", "Palomar preflight")):
                        self.assertEqual(text in summary, field in keys)
                    self.assertEqual(EXTRA["controls"]["date"] in summary, "controls" in keys)
                    self.assertNotIn(EXTRA["review"]["date"], row)

    def test_review_is_one_label_with_details_only_in_receipt(self):
        for prior, later in ((True, False), (False, True), (True, True)):
            with self.subTest(prior=prior, later=later):
                item = paper()
                if prior:
                    item["evidence"].update(review_kinds=["ai", "external-ai"],
                                            review="Reviewed a previous edition.")
                if later:
                    item["supplement"] = {"review": EXTRA["review"]}
                saved = deepcopy(item)
                row = board.line(item)
                self.assertEqual(item, saved)
                self.assertEqual(row.count("Cross-model AI review"), 1)
                self.assertEqual(row.count("external-ai"), 1)
                for text in ("<dt>Review", item["evidence"]["review"], "2026-12-27",
                             "Model", "Compared A", "12 pages", "After release"):
                    self.assertNotIn(text, row)
                self.assertIn('href="https://example.org/edition.pdf"', row)
                self.assertIn("Receipt (JSON)", row)
                if later:
                    data = board.encode(item)
                    self.assertIn(b"Model <AI>", data)
                    self.assertIn(b"Compared A & B.", data)

    def test_unchanged_proof_controls_can_predate_the_current_edition(self):
        item = paper()
        item["supplement"] = deepcopy(EXTRA)
        item["evidence"].update(control_count=8, controls_kind="observed", controls="Eight checks.",
                                review_kinds=["human"], review="Human reader.", kernel_kind="lean-replay")
        page = board.render({"901": item}, 1).decode()
        self.assertIn("Lean + replay", page)
        self.assertIn('data-review="human external-ai"', page)
        self.assertNotIn("AI", page.split("</header>", 1)[0])
        self.assertEqual(page.split('<div id="records">', 1)[1].count("Cross-model AI review"), 1)
        self.assertEqual(page.count('datetime="2026-12-28"'), 1)
        self.assertIn("8 recorded", page)
        self.assertNotIn("12 recorded", page)
        self.assertIn("4 type tests", page)
        self.assertIn("Tests on v1.0.0", page)
        self.assertNotIn("after release", page)
        self.assertNotIn("Later controls", page)
        self.assertIn("Eight checks.", page)
        self.assertNotIn("Human reader.", page)
        self.assertNotIn("Model &lt;AI&gt;", page)
        self.assertNotIn("Compared A &amp; B.", page)
        self.assertNotIn("12 pages", page)
        self.assertIn('href="https://example.org/edition.pdf"', page)
        self.assertIn('href="https://example.org/tests?a=1&amp;b=2"', page)
        self.assertIn("Four changes rejected.", page)

    def test_editorial_edition_keeps_main_and_auxiliary_statement_links(self):
        item = paper()
        proof = item["proof_revision"]
        item["contracts"]["additional"] = [dict(
            url=f"{board.PUBLIC}/blob/{proof}/problems/901-example/formal/checks/fibres/spec.json",
            claims=[dict(theorem="Example.control", id="even-control", type="n = 2")])]
        revised = dict(item, tag="example-v1.0.2", release_commit="c" * 40)
        for edition in (item, revised):
            row = board.line(edition)
            for claim in ("exact", "even-control"):
                anchor = f"stmt-901-{proof}-{claim}"
                self.assertEqual(row.count(f'id="{anchor}"'), 1)
                self.assertEqual(row.count(f'href="#{anchor}"'), 1)

    def test_changed_proof_cannot_reuse_a_statement_link(self):
        item = paper()
        old = f'stmt-901-{item["proof_revision"]}-exact'
        self.assertIn(f'id="{old}"', board.line(item))
        item["proof_revision"] = "b" * 39 + "c"
        with self.assertRaises(ValueError):
            board.line(item)
        item["hosted"]["workflow_commit"] = item["proof_revision"]
        item["contracts"]["claims"][0]["type"] = "n < 3"
        row = board.line(item)
        self.assertNotIn(old, row)
        new = f'stmt-901-{item["proof_revision"]}-exact'
        self.assertIn(f'id="{new}"', row)
        self.assertIn(f'href="#{new}"', row)

    def test_search_and_index_scope(self):
        item = paper()
        item["evidence"].update(sources=[board.PUBLIC + "/blob/" + "a"*40 + "/problems/901-example/formal/Specification.lean"],
                                kernel_kind="lean-replay")
        item["supplement"] = deepcopy(EXTRA)
        saved = deepcopy(item)
        row = board.line(item)
        self.assertLess(row.index("A bound."), row.index("Read paper"))
        self.assertIn('Specification.lean">Definitions</a>', row)
        self.assertIn('data-replayed="yes"', row)
        self.assertIn('data-kernel="second-selected"', row)
        self.assertEqual(board.overview(item), dict(scope="A bound.", outside="Examples.",
                         build_kind="fresh", kernel_kind="lean-replay", review_kinds=["external-ai"],
                         controls_kind="observed", palomar="preflight"))
        self.assertEqual(saved, item)
        self.assertIsNone(board.overview(paper())["palomar"])
        self.assertEqual(board.overview(paper())["review_kinds"], [])

    def test_primary_and_expandable_evidence(self):
        row = board.line(paper())
        primary, detail = row.split('<details class="theorems">')
        for text in ("A bound.", "Examples.", "No test reported.", "Receipt (JSON)"):
            self.assertIn(text, primary)
        for text in ("Example.bound", "Compiled.", "Lean.", "Revisions", "inventory"):
            self.assertIn(text, detail)
        self.assertIn('data-tests="unknown"', primary)
        self.assertIn('data-kernel="lean"', primary)

    def test_comparison_status(self):
        for status, label in (("registered", "Registered"), ("verified", "Verification passed"),
                              ("preflight", "Preflight passed")):
            item = paper()
            item["supplement"] = {"palomar": dict(EXTRA["palomar"], status=status, count=2)}
            row = board.line(item)
            self.assertIn(f'href="https://example.org/report">{label}</a>', row)
            self.assertIn('href="https://example.org/source"', row)
            self.assertIn("2 comparisons", row.split("</summary>", 1)[1])
            self.assertIn("Palomar " + status, row.split("</summary>", 1)[0])
            self.assertIn("Adapted bound only.", row)
            self.assertEqual("Registered" in row, status == "registered")
            self.assertNotIn("registration", row)
            page = board.render({"901": item}, 1).decode()
            self.assertIn("two independent kernels", page)
            self.assertIn("selected", page)
            self.assertIn("registration", page)


if __name__ == "__main__":
    unittest.main()
