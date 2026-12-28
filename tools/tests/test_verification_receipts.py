"""Offline receipt checks using two tiny editions and a separate supplemental workflow."""
from pathlib import Path
import sys
from types import SimpleNamespace
import unittest
from unittest.mock import Mock, patch

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "tools/skills/project-lemma-publication/scripts"))
import verification_receipts as receipts
from catalogue_inputs import Inputs

PROOF, EDITION, DIGEST = "a" * 40, "b" * 40, "c" * 64
TAG = "alpha-v2.0.1"
LINK = receipts.PUBLIC + "/actions/runs/42/attempts/1"
JOB = dict(id=11, name="Proof gate", conclusion="success")


def note(tag=TAG):
    folder = "901-alpha" if tag == TAG else "902-beta"
    return dict(tag=tag, contract_sha256=DIGEST, build_kind="fresh", kernel_kind="lean",
                controls_kind="observed", control_count=1, review_kinds=["ai"],
                sources=[f"{receipts.PUBLIC}/blob/{PROOF}/problems/{folder}/PUBLICATION.md"],
                build="Clean replay.", kernel="Lean.", controls="One changed type.",
                scope="The finite bound.", outside="The example.", review="AI review.")


def run(**changes):
    data = dict(id=42, run_attempt=1, status="completed", conclusion="success", event="push",
                repository=receipts.PROJECT, head_repository=receipts.PROJECT,
                head_sha=PROOF, path=".github/workflows/alpha.yml")
    return {**data, **changes}


class ReceiptTests(unittest.TestCase):
    def test_display_keeps_the_full_type_without_trailing_source_space(self):
        from html import unescape
        from verification_dashboard import statement
        text = "∀ n, \n  n < 3 → n ≤ 2"
        rendered = statement(text)
        self.assertNotIn(" \n", rendered)
        self.assertNotIn("<", rendered)
        self.assertEqual(unescape(rendered), text)

    def test_prepare_is_bound_to_the_tag_and_never_overwrites(self):
        from hashlib import sha256
        import tempfile

        folder = "problems/901-alpha"
        inventory = folder + "/formal/theorem-contracts.json"

        def git(cmd):
            self.assertIn("--no-replace-objects", cmd)
            if "rev-parse" in cmd:
                self.assertEqual(cmd[-1], f"refs/tags/{TAG}^{{commit}}")
                return EDITION.encode()
            if "-d" in cmd:
                self.assertEqual(cmd[-1], EDITION + ":problems")
                return b"902-beta\n901-alpha\n"
            if "cat-file" in cmd:
                self.assertEqual(cmd[-1], EDITION + ":" + inventory)
                return b"claims"
            self.assertIn(EDITION, cmd)
            return (folder + "/PUBLICATION.md\n").encode()

        with tempfile.TemporaryDirectory() as tmp, patch.object(receipts.subprocess, "check_output", git):
            root = Path(tmp)
            (root / "editions/verification").mkdir(parents=True)
            with self.assertRaises(ValueError):
                receipts.prepare(root, "../" + TAG)
            path = receipts.prepare(root, TAG)
            draft = receipts.read_json(path)
            self.assertEqual(draft["contract_sha256"], sha256(b"claims").hexdigest())
            self.assertEqual(draft["sources"], [f"{receipts.PUBLIC}/blob/{EDITION}/{folder}/PUBLICATION.md"])
            with self.assertRaises(ValueError):
                receipts.validate_note(draft, TAG, draft["contract_sha256"], False)
            path.write_bytes(b"a completed review")
            with self.assertRaises(FileExistsError):
                receipts.prepare(root, TAG)
            self.assertEqual(path.read_bytes(), b"a completed review")

    def test_sources_belong_to_this_edition_and_problem(self):
        record = dict(tag=TAG, release_commit=EDITION, proof_revision=PROOF,
                      contracts={"path": "problems/901-alpha/formal/theorem-contracts.json"},
                      evidence=note())
        with patch.object(receipts.subprocess, "check_output", return_value=b"blob\n"):
            receipts.check_sources(ROOT, [record])
            for source in (note("beta-v1.0.0")["sources"][0],
                           note()["sources"][0].replace(PROOF, "f" * 40)):
                with self.assertRaisesRegex(ValueError, "cited paper"):
                    receipts.check_sources(ROOT, [dict(record, evidence={"sources": [source]})])

    def test_pdf_reader_must_match_the_paper_and_release(self):
        folder = "problems/901-alpha"
        reader = f"{receipts.PUBLIC}/blob/{EDITION}/{folder}/paper/readback.py"
        proof = f"{receipts.PUBLIC}/blob/{PROOF}/{folder}/formal/readback.py"
        record = dict(tag=TAG, release_commit=EDITION, proof_revision=PROOF,
                      contracts={"path": folder + "/formal/theorem-contracts.json"})
        with patch.object(receipts.subprocess, "check_output", return_value=b"blob\nblob\n"):
            receipts.check_sources(ROOT, [dict(record, evidence={"sources": [proof, reader]})])
            for wrong in (reader.replace(EDITION, PROOF), reader.replace("901-alpha", "902-beta")):
                with self.subTest(wrong=wrong), self.assertRaisesRegex(ValueError, "PDF reader"):
                    receipts.check_sources(ROOT, [dict(record, evidence={"sources": [proof, wrong]})])

    def test_duplicate_nested_key_even_when_escaped(self):
        data = Mock()
        data.read_bytes.return_value = b'{"jobs":[{"id":1},{"id":2}]}'
        self.assertEqual(receipts.read_json(data)["jobs"][1]["id"], 2)
        data.read_bytes.return_value = br'{"jobs":[{"id":1,"\u0069d":2}]}'
        with self.assertRaisesRegex(ValueError, "Duplicate"):
            receipts.read_json(data)

    def test_public_assessment(self):
        receipts.validate_note(note(), TAG, DIGEST, False)
        receipts.validate_note(dict(note(), controls_kind="unknown", control_count=None), TAG, DIGEST, False)
        # A supplemental record can describe observed controls without claiming a total.
        receipts.validate_note(dict(note(), build_kind="supplemental", control_count=None), TAG, DIGEST, True)
        for change in (
            dict(contract_sha256="d" * 64), dict(tag="alpha-v2.0.0"), dict(build_kind="supplemental"),
            dict(kernel_kind="unlisted"), dict(review_kinds=["ai", "ai"]), dict(review_kinds=["editorial"]),
            dict(controls_kind="unknown"), dict(control_count=True), dict(control_count=0),
            dict(scope=r"See tmp\checks\draft.txt"), dict(review=r"See \\machine\notes\review"),
            dict(outside="See /home/example/notes"),
            dict(sources=[LINK]), dict(sources=note()["sources"] * 2),
            dict(sources=note()["sources"] + ["https://example.org/unchecked"]),
            dict(sources=[note()["sources"][0].replace(PROOF, "main")]), dict(extra="unreviewed"),
        ):
            with self.subTest(change=change), self.assertRaises(ValueError):
                receipts.validate_note(dict(note(), **change), TAG, DIGEST, False)

    def test_attempt_listing_matches_run_and_each_job(self):
        repo = {"full_name": receipts.PROJECT}
        workflow = run(repository=repo, head_repository=repo)
        report = dict(JOB, name="Clean Lean build and theorem audits")
        marker = dict(name="Referee proof audit passed", conclusion="success")
        job = dict(report, run_id=42, run_attempt=1, head_sha=PROOF, status="completed", steps=[marker])
        reference = dict(run_id=42, attempt=1, tag=TAG, proof_workflow_result=None)
        listing = dict(total_count=1, jobs=[job])
        inputs = SimpleNamespace(actions={"page": {"workflow_runs": [workflow]}},
                                 actions_get=Mock(return_value=listing))
        self.assertEqual(receipts._attempt(inputs, {}, reference, PROOF, "901")["jobs"], [report])
        inputs.actions_get.assert_called_once_with(receipts.ACTIONS + "runs/42/attempts/1/jobs?per_page=100")
        for changed in (dict(total_count=2), dict(jobs=[dict(job, run_attempt=2)]),
                        dict(jobs=[dict(job, head_sha=EDITION)]), dict(jobs=[dict(job, conclusion="skipped")]),
                        dict(jobs=[job, dict(job, name="Another job")], total_count=2)):
            inputs.actions_get.return_value = dict(listing, **changed)
            with self.subTest(changed=changed), self.assertRaises(ValueError):
                receipts._attempt(inputs, {}, reference, PROOF, "901")

        # An editorial edition may pin an attempt missing from the recent workflow listing.
        key = "runs/42/attempts/1"
        saved = {key: workflow, key + "/jobs?per_page=100": listing}
        older = Inputs([dict(tag_name=TAG, draft=False, prerelease=False, assets=[])], saved=saved)
        self.assertEqual(receipts._attempt(older, {}, reference, PROOF, "901")["url"], LINK)
        # A green attempt with only ancillary jobs or a skipped proof step is insufficient.
        for wrong in (dict(job, name="Build PDF"), dict(job, steps=[]),
                      dict(job, steps=[dict(marker, conclusion="skipped")])):
            older.actions[key + "/jobs?per_page=100"] = dict(listing, jobs=[wrong])
            with self.subTest(wrong=wrong), self.assertRaisesRegex(ValueError, "proof audit"):
                receipts._attempt(older, {}, reference, PROOF, "901")
        older.actions[key + "/jobs?per_page=100"] = listing
        older.actions[key] = dict(workflow, run_attempt=2)
        with self.assertRaises(ValueError):
            receipts._attempt(older, {}, reference, PROOF, "901")

    def test_frozen_checkout_is_distinct_from_workflow(self):
        run_id = 46665682010
        workflow = run(id=run_id, head_sha=EDITION, path=".github/workflows/problem-002-frozen-replay.yml")
        result = dict(proof_revision=PROOF, supplemental=dict(run_id=run_id, workflow_head=EDITION,
                      conclusion="success", job_ids={JOB["name"]: JOB["id"]}))
        ref = dict(tag="cover-40-12-2-v2.0.5", run_id=run_id, attempt=None, proof_workflow_result=result)

        def attempt(proof=PROOF, run=workflow, jobs=None):
            saved = {str(run_id): dict(run=run, jobs=jobs if jobs is not None else [JOB])}
            return receipts._attempt(None, saved, ref, proof, "002")

        self.assertEqual(attempt()["workflow_commit"], EDITION)
        for change in (dict(proof=EDITION), dict(run=dict(workflow, head_sha=PROOF)),
                       dict(run=dict(workflow, path=".github/workflows/unrelated.yml")),
                       dict(jobs=[dict(JOB, id=12)]), dict(jobs=[dict(JOB, id=12), JOB])):
            with self.subTest(change=change), self.assertRaises(ValueError):
                attempt(**change)

    def test_assembly_keeps_contract_ids_local_to_each_edition(self):
        # Both public inputs have the same local ID but different statements.
        tags = {"901": TAG, "902": "beta-v1.0.0"}
        rows = {n: dict(tag=t, proof_revision=PROOF, release_commit=EDITION if n == "901" else PROOF,
                        verification=LINK if n == "901" else LINK.replace("/42/", "/43/"),
                        published="2026-12-27") for n, t in tags.items()}
        releases = [dict(tag_name=t, assets=[dict(name=t + "-sources.zip", size=5, digest="sha256:" + DIGEST,
                        browser_download_url=f"{receipts.PUBLIC}/releases/download/{t}/{t}-sources.zip")])
                    for t in tags.values()]
        docs = {t: note(t) for t in tags.values()}
        docs[tags["902"]]["contract_sha256"] = "e" * 64
        docs["legacy-attempts"] = {
            "42": dict(run=run(), jobs=[JOB]),
            "43": dict(run=run(id=43, path=".github/workflows/beta.yml"), jobs=[dict(JOB, id=12)]),
        }

        def package(root, item):
            claim = dict(id="common", theorem="Bound", type="True" if item["tag"] == TAG else "0 = 0")
            return dict(item, contracts=dict(sha256=DIGEST if item["tag"] == TAG else "e" * 64, claims=[claim]))

        def reference(root, number, tag, proof, commit, proof_link):
            return dict(tag=tag, run_id=42 if tag == TAG else 43, attempt=1,
                        proof_link=proof_link, proof_workflow_result=None)

        with patch.object(receipts, "read_json", side_effect=lambda path: docs[path.stem]), \
                patch.object(Path, "is_file", return_value=True), patch.object(receipts, "check_sources"), \
                patch.object(receipts, "material", side_effect=package), patch.object(receipts, "checks", reference):
            result = receipts.assemble(ROOT, rows, releases, None)
            self.assertEqual([r["basis"] for r in result.values()], ["earlier-proof", "same-commit"])
            self.assertEqual([r["contracts"]["claims"][0]["type"] for r in result.values()], ["True", "0 = 0"])
            with self.assertRaisesRegex(ValueError, "Duplicate"):
                receipts.assemble(ROOT, rows, releases + releases[:1], None)
            with self.assertRaisesRegex(ValueError, "Duplicate"):
                receipts.assemble(ROOT, {**rows, "903": rows["901"]}, releases, None)
            with patch.dict(docs, {TAG: dict(note(), contract_sha256="d" * 64)}), self.assertRaises(ValueError):
                receipts.assemble(ROOT, rows, releases, None)
            with patch.dict(rows["901"], proof_revision=EDITION), self.assertRaises(ValueError):
                receipts.assemble(ROOT, rows, releases, None)


if __name__ == "__main__":
    unittest.main()
