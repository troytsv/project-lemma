"""Separate proof evidence from release actions and unexecuted test inputs."""
from hashlib import sha256
import json
from pathlib import Path
import sys
import unittest
from unittest.mock import patch

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "tools/skills/project-lemma-publication/scripts"))
import verification_inputs as evidence


class EvidenceTests(unittest.TestCase):
    tag = "example-v2.0.1"
    commit = "a" * 40
    proof = "b" * 40
    link = evidence.PUBLIC + "/actions/runs/23/attempts/2"
    inventory = "problems/999-example/formal/theorem-contracts.json"
    contracts = b'{"claims":[{"id":"same","theorem":"Example.one","type":"True"}]}'
    test_file = "problems/999-example/formal/changed-types.json"

    def setUp(self):
        self.files = {self.commit + ":" + self.inventory: self.contracts,
                      self.commit + ":" + self.test_file: b'{"same":["True","False"]}'}

    def read(self, proof=None, link=None):
        with patch.object(evidence, "_read", return_value=self.files):
            return evidence.checks(ROOT, "999", self.tag, proof or self.commit, self.commit, proof_link=link)

    def test_new_edition_before_site_commit(self):
        action = {"key": "v2.0.1.github.release", "outcome": "confirmed",
                  "utc": "2026-12-01T00:00:00Z", "evidence": "unstructured detail"}
        raw = json.dumps(action, indent=2).encode() + b"\n"
        with patch.object(Path, "is_file", side_effect=[True, False]), patch.object(Path, "read_bytes", return_value=raw):
            row = self.read(link=self.link)
        self.assertIsNone(row["proof_workflow_result"])
        self.assertEqual((row["run_id"], row["attempt"]), (23, 2))
        self.assertEqual(row["publication_action"]["sha256"], sha256(raw).hexdigest())
        self.assertNotIn("unstructured detail", json.dumps(row))
        self.assertEqual(row["test_inputs"][0]["kind"], "edits by contract ID")
        # Git publishes LF, so the same JSON with CRLF would produce a stale hash.
        with patch.object(Path, "is_file", side_effect=[True, False]), \
                patch.object(Path, "read_bytes", return_value=raw.replace(b"\n", b"\r\n")):
            with self.assertRaisesRegex(ValueError, "LF"):
                self.read(link=self.link)

    def test_catalogue_cannot_substitute_another_edition_or_attempt(self):
        article = dict(tag=self.tag, proof_revision=self.commit, release_commit=self.commit, verification=self.link)
        with patch.object(evidence, "_action", return_value={}):
            self.files["HEAD:docs/catalogue.json"] = json.dumps({"papers": {"999": article}})
            self.assertEqual(self.read()["proof_link"], self.link)
            with self.assertRaisesRegex(ValueError, "proof link"):
                self.read(link=self.link[:-1] + "1")
            article["tag"] = "example-v2.0.0"
            self.files["HEAD:docs/catalogue.json"] = json.dumps({"papers": {"999": article}})
            with self.assertRaisesRegex(ValueError, "proof link"):
                self.read()
            with self.assertRaisesRegex(ValueError, "attempt"):
                self.read(link=self.link.split("/attempts/")[0])

    def test_ambiguous_action(self):
        with patch.object(Path, "is_file", return_value=True), self.assertRaisesRegex(ValueError, "ambiguous"):
            self.read(link=self.link)
        raw = b'{"outcome":"rejected","outcome":"confirmed"}'
        with patch.object(Path, "is_file", side_effect=[True, False]), patch.object(Path, "read_bytes", return_value=raw):
            with self.assertRaisesRegex(ValueError, "Duplicate key"):
                self.read(link=self.link)

    def test_earlier_proof_requires_identical_inputs(self):
        row = dict(number="999", predecessor="example-v2.0.0", proof_revision=self.proof,
                   inventory=self.inventory, contracts=1, primary_url=self.link,
                   inventory_sha256=sha256(self.contracts).hexdigest())
        self.files[self.commit + ":editions/series.json"] = json.dumps({self.tag: row})
        for path in (self.inventory, self.test_file):
            self.files[self.proof + ":" + path] = self.files[self.commit + ":" + path]
        self.assertEqual(self.read(self.proof)["series_predecessor"], row["predecessor"])
        for path in (self.inventory, self.test_file):
            with self.subTest(path=path), patch.dict(self.files, {self.proof + ":" + path: b"{}"}):
                with self.assertRaisesRegex(ValueError, "Proof inputs differ"):
                    self.read(self.proof)
        with self.assertRaisesRegex(ValueError, "series evidence"):
            self.read(self.commit)

    def test_tag_and_test_identity(self):
        with patch.object(evidence.subprocess, "check_output", return_value=(self.proof + " commit 1\nx\n").encode()):
            with self.assertRaisesRegex(ValueError, "Different release commit"):
                evidence._read(ROOT, self.tag, self.commit, [])
        claims = json.loads(self.contracts)["claims"]
        variants = [{"theorem": "Example.one", "type": "False"}]
        self.assertEqual(evidence._test_input("alterations", variants, claims), ("variants by theorem name", 1))
        variants[0]["theorem"] = "Elsewhere.one"
        with self.assertRaisesRegex(ValueError, "Unknown theorem"):
            evidence._test_input("alterations", variants, claims)
        self.assertEqual(evidence._test_input("spectrum-mutations", {"same": ["False"]}, claims)[1], 1)
        with self.assertRaisesRegex(ValueError, "spectrum variants"):
            evidence._test_input("spectrum-mutations", {"same": "False"}, claims)

    def test_frozen_supplement_reports_only_the_verified_run(self):
        path = "problems/002-cover-40-12-2/hosted-exact-source-receipt.json"
        raw = (ROOT / path).read_bytes()
        receipt = json.loads(raw)
        proof = receipt["release_revision"]
        ref = evidence._reference(self.commit, path, raw)
        digest = receipt["supplemental_workflow"]["hashed_gate_inputs"]["theorem-contracts.json"]
        row = evidence._supplement(raw, ref, proof, digest, 42)
        self.assertEqual(set(row), set(ref) | {"proof_tag", "proof_revision", "supplemental"})
        self.assertEqual(row["proof_revision"], proof)
        job = row["supplemental"]
        self.assertEqual((job["run_id"], job["conclusion"]), (46665682010, "success"))
        self.assertNotEqual(job["workflow_head"], proof)
        with self.assertRaisesRegex(ValueError, "supplemental receipt"):
            evidence._supplement(raw + b" ", ref, proof, digest, 42)
        for args in ((job["workflow_head"], digest, 42), (proof, "0" * 64, 42), (proof, digest, 41)):
            with self.subTest(args=args), self.assertRaisesRegex(ValueError, "proof or contract"):
                evidence._supplement(raw, ref, *args)

    def test_separate_case_replay_is_bound_to_the_manifest(self):
        folder = ROOT / "problems/005-interval-semigroup-chomp/data"
        raw = (folder / "manifest.json").read_bytes()
        replay = json.loads((folder / "independent-replay.json").read_bytes()), {}
        manifest = json.loads(raw), {"sha256": sha256(raw).hexdigest()}
        self.assertEqual(evidence._data_replay(replay, manifest)["cases"], 22)
        replay[0]["cases"][0]["entries"] += 1
        with self.assertRaisesRegex(ValueError, "Different replay case"):
            evidence._data_replay(replay, manifest)


if __name__ == "__main__":
    unittest.main()
