"""Offline adverse controls for detached editorial delivery records."""
from copy import deepcopy
from hashlib import sha256
import json
from pathlib import Path
import sys
import unittest
from unittest.mock import patch

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "tools"))
import check_delivery as delivery


class DeliveryTest(unittest.TestCase):
    def test_direct_receipt_matches_a_whole_attempt(self):
        paper = {"version": "1.0.0", "tag": "example-v1.0.0", "published": "2026-12-21",
                 "release_commit": "1" * 40, "proof_revision": "1" * 40,
                 "pdf_sha256": sha256(b"paper").hexdigest(),
                 "release": delivery.PUBLIC + "/releases/tag/example-v1.0.0",
                 "pdf": delivery.PUBLIC + "/releases/download/example-v1.0.0/example-v1.0.0.pdf",
                 "proof": delivery.PUBLIC + "/tree/example-v1.0.0/problems/999-example/formal",
                 "statement": delivery.PUBLIC + "/blob/" + "1" * 40 + "/problems/999-example/Statement.lean",
                 "verification": delivery.PUBLIC + "/actions/runs/77/attempts/10"}
        record = {"key": "v1.0.0.github.release", "outcome": "confirmed",
                  "evidence": f"{paper['release']} published 2026-12-21T08:00:00Z at "
                              f"{paper['release_commit']}. Verified by {paper['verification']}."}
        with patch.object(delivery, "validated_edition", return_value=None), \
                patch.object(delivery, "git", side_effect=[b"1" * 40, b"paper"] * 2), \
                patch.object(Path, "read_bytes", return_value=json.dumps(record).encode()):
            self.assertIsNone(delivery.verify_article("999", paper))
            paper["verification"] = paper["verification"][:-1]
            with self.assertRaisesRegex(ValueError, "exact run attempt"):
                delivery.verify_article("999", paper)

    def test_reconcile(self):
        receipt = ROOT / "editions/receipts/019-six-point-reflections/v2.0.2.github.release/delivery.json"
        record = json.loads(receipt.read_bytes())
        actual = json.loads((ROOT / "editions/series.json").read_bytes())[record["tag"]]
        contracts = json.dumps({"claims": [None] * actual["contracts"]}).encode()
        digest = sha256(contracts).hexdigest()
        actual["inventory_sha256"] = digest
        record["proof"]["inventory_sha256"] = digest

        def query(repo, cmd, *args):
            return record["commit"].encode() if cmd == "rev-parse" else contracts

        with patch.object(delivery, "git", side_effect=query), \
             patch.object(delivery, "validated_edition", return_value=actual):
            self.assertEqual(delivery.verify(record), (record["tag"], record["commit"]))
            for section, key, value in ((None, "commit", "f" * 40), ("proof", "contracts", 1),
                                        ("proof", "primary_url", "https://example.org/"),
                                        ("sha256", record["tag"] + ".pdf", "0" * 64),
                                        ("jobs", "Independent reflection checks", "failure"),
                                        (None, "url", "https://example.org/")):
                changed = deepcopy(record)
                (changed[section] if section else changed)[key] = value
                with self.subTest(key=key), self.assertRaises(ValueError):
                    delivery.verify(changed)

    def test_frozen_replay(self):
        row = json.loads((ROOT / "editions/series.json").read_bytes())["cover-40-12-2-v2.0.3"]
        raw = (ROOT / row["folder"] / "hosted-exact-source-receipt.json").read_bytes()
        job = json.loads(raw)["supplemental_workflow"]
        run = dict(id=job["run_id"], head_sha=job["workflow_head"], conclusion="success",
                   path=".github/workflows/problem-002-frozen-replay.yml")
        with patch.object(delivery, "git", return_value=raw) as get:
            delivery.verify_proof_run(row, "tag-sha", run)
            get.assert_called_once_with(ROOT, "show", "tag-sha:" + row["folder"]
                                        + "/hosted-exact-source-receipt.json")
            for changed in (dict(id=1), dict(path="another.yml"), dict(conclusion="failure"),
                            dict(head_sha=row["proof_revision"])):
                with self.subTest(changed=changed), self.assertRaises(ValueError):
                    delivery.verify_proof_run(row, "tag-sha", run | changed)
            for changed in (dict(number="009"), dict(proof_revision="0" * 40), dict(contracts=1),
                            dict(inventory_sha256="0" * 64), dict(primary_url=row["primary_url"] + "0")):
                with self.subTest(changed=changed), self.assertRaises(ValueError):
                    delivery.verify_proof_run(row | changed, "tag-sha", run)
            get.return_value = raw + b" "
            with self.assertRaises(ValueError):
                delivery.verify_proof_run(row, "tag-sha", run)
