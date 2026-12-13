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
