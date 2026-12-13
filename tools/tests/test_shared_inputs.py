"""Offline regression tests for proofs using 001's Lake environment."""
import ast
from fnmatch import fnmatchcase
import json
from pathlib import Path
import sys
import unittest
from unittest.mock import patch

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "tools"))
import verify_series as verify


USERS = {"003", "004", "006", "007", "008", "009", "010"}
PINS = {"problems/001-mills-number-14/formal/" + name
        for name in ("lakefile.toml", "lake-manifest.json", "lean-toolchain")}
PAPERS = {p["number"]: p for p in json.loads((ROOT / "editions/series.json").read_bytes()).values()}


class SharedInputs(unittest.TestCase):
    def test_push_filters(self):
        for number in USERS:
            paper = PAPERS[number]
            stem = paper["predecessor"].rsplit("-v", 1)[0]
            workflow = f".github/workflows/{stem}.yml"
            text = (ROOT / workflow).read_text(encoding="utf-8")
            with self.subTest(number=number):
                self.assertIn("working-directory: problems/001-mills-number-14/formal\n", text)
                push = text.split("\n  push:\n", 1)[1].split("\n  workflow_dispatch:", 1)[0]
                self.assertIn(f"branches: [main, release/{stem}]", push)
                # These seven filters use inline lists of quoted positive patterns.
                patterns = ast.literal_eval(push.split("    paths: ", 1)[1])
                self.assertTrue(PINS <= set(patterns))
                for path in [workflow, paper["folder"] + "/formal/new/unknown.lean",
                             verify.TOOLS + "formal_gate.py", verify.TOOLS + "referee_replay.py"]:
                    self.assertTrue(any(fnmatchcase(path, p) for p in patterns), path)
                for path in ["docs/index.html", "problems/001-mills-number-14/formal/L14.lean"]:
                    self.assertFalse(any(fnmatchcase(path, p) for p in patterns), path)

    def test_series_selection(self):
        self.assertEqual(USERS, verify.LAKE_USERS)
        self.assertEqual(PINS, set(verify.LAKE_PINS))
        files = {path: "old" for path in PINS}
        files["tools/tests/test_referee.py"] = "old"
        for script in ["formal_gate", "referee", "referee_replay", "referee_statements"]:
            files[verify.TOOLS + script + ".py"] = "old"
        for number in USERS | {"005"}:
            paper = PAPERS[number]
            stem = paper["predecessor"].rsplit("-v", 1)[0]
            files[f".github/workflows/{stem}.yml"] = "old"
            selected = verify.selected(files, number, paper)
            self.assertEqual(PINS.intersection(selected), PINS if number in USERS else set())

    def test_each_pin_check_uses_its_own_revision(self):
        current = {path: "100644:abc" for path in PINS}
        for number in USERS:
            paper = PAPERS[number]
            revision = paper["proof_revision"]
            for path in PINS:
                for bad in ["100644:def", "100755:abc", None]:
                    prior = current.copy()
                    if bad is None:
                        del prior[path]
                    else:
                        prior[path] = bad
                    trees = {"HEAD": current, revision: prior}
                    with self.subTest(number=number, path=path, bad=bad), \
                         patch.object(verify, "tree", side_effect=trees.__getitem__), \
                         self.assertRaisesRegex(ValueError, f"{number} differs from {revision} at {path}"):
                        verify.pins([(number, "", paper)])


if __name__ == "__main__":
    unittest.main()
