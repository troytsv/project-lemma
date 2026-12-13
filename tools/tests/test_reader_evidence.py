"""Exercise the proof-reuse decision without reading or changing the user's Git index."""
from pathlib import Path
import sys
import unittest
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
import reader_evidence as evidence


class ProofInputs(unittest.TestCase):
    def eligible(self, extra="", changed=False):
        def query(command, *args):
            if command == "show":
                suffix = b"altered" if changed and args[0].startswith("HEAD:") else b""
                return b"\n  lean:\n    name: Clean Lean build and theorem audits\n" + suffix
            self.assertEqual(command, "diff")
            self.assertIn("--no-renames", args)
            self.assertIn(evidence.PAPER, args)
            self.assertIn(evidence.TOOLS + "formal_gate.py", args)
            self.assertIn(evidence.TOOLS + "referee*.py", args)
            return (evidence.PAPER + "/paper/paper.tex\0" + extra).encode()

        with patch.object(evidence, "git", side_effect=query):
            return evidence.same_proof()

    def test_unchanged_and_changed_inputs(self):
        self.assertTrue(self.eligible())
        for subpath in ("formal/replay.py", "formal/New.lean", "Statement.lean",
                        "checks/prime/EXCEPTIONS.md", "future-input"):
            with self.subTest(subpath=subpath):
                self.assertFalse(self.eligible(evidence.PAPER + "/" + subpath))
        self.assertFalse(self.eligible(evidence.TOOLS + "referee.py"))
        self.assertFalse(self.eligible(changed=True))
