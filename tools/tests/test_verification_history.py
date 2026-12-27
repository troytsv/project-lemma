"""Controls for the historical release index, independent of the live GitHub API."""
from hashlib import sha256
import json
from pathlib import Path
import subprocess
import sys
import tempfile
from types import SimpleNamespace
import unittest
from unittest.mock import patch

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "tools/skills/project-lemma-publication/scripts"))
import verification_history as index
import verification_dashboard as board


def release(tag):
    base = f"{index.PUBLIC}/releases/download/{tag}/"
    return dict(tag_name=tag, draft=False, prerelease=False, published_at="2026-12-01T00:00:00Z",
                html_url=f"{index.PUBLIC}/releases/tag/{tag}",
                assets=[dict(name=tag + suffix, state="uploaded", digest="sha256:" + "f" * 64,
                             size=42, browser_download_url=base + tag + suffix)
                        for suffix in (".pdf", "-sources.zip")])


class HistoryTests(unittest.TestCase):
    old = "latin-rectangle-imbalance-v1.0.0"
    current = "latin-rectangle-imbalance-v1.0.1"
    workflow = """name: Problem 010 verification
on:
  push:
jobs:
  conventional:
    name: Exact example replay
  manuscript:
    name: Compile manuscript and bibliography
  lean:
    name: Clean Lean build and theorem audits
"""

    def setUp(self):
        self.saved = index.read_json(ROOT / "editions/verification/earlier-runs.json")
        self.record = self.saved[self.old]
        self.commit = self.record["release_commit"]
        self.releases = [release(self.current), release(self.old)]
        self.row = dict(tag=self.current, release_commit="b" * 40, proof_revision="b" * 40,
                        pdf_sha256="f" * 64, verification=index.PUBLIC + "/actions/runs/71/attempts/1")

    def collect(self, present=True):
        def git(command, *, input, env):
            objects = {f"refs/tags/{self.old}^{{commit}}": (self.commit, "commit", b""),
                       f"refs/tags/{self.current}^{{commit}}": ("b" * 40, "commit", b""),
                       f"refs/tags/{self.old}:.github/workflows/latin-rectangle-imbalance.yml":
                           ("a" * 40, "blob", self.workflow.encode())}
            result = b""
            for key in input.decode().splitlines():
                if key in objects:
                    oid, kind, raw = objects[key]
                    result += f"{oid} {kind} {len(raw)}\n".encode() + raw + b"\n"
                else:
                    result += f"{key} missing\n".encode()
            return result

        with patch.object(index.subprocess, "check_output", side_effect=git), \
                patch.object(Path, "is_file", return_value=present), \
                patch.object(index, "read_json", return_value={self.old: self.record}):
            return index.history(ROOT, {"010": self.row}, self.releases)

    def test_observed_and_unrecorded_editions(self):
        before, current = self.collect(False)
        self.assertIsNone(before["verification"])
        self.assertIsNone(before["proof_revision"])
        old, latest = self.collect()
        self.assertEqual(latest, current)
        self.assertEqual(old, dict(before, proof_revision=self.commit,
                                    verification=index.PUBLIC + "/actions/runs/46602338184/attempts/1"))
        self.releases.reverse()
        self.assertEqual(self.collect(), [old, latest])

    def test_earlier_proof_reference_must_agree(self):
        self.row["proof_revision"] = self.commit
        self.assertEqual(self.collect(False)[0]["verification"], self.row["verification"])
        with self.assertRaisesRegex(ValueError, "Conflicting historical run"):
            self.collect()
        self.row["verification"] = index.PUBLIC + "/actions/runs/46602338184/attempts/1"
        self.assertEqual(self.collect(), self.collect(False))
        self.row["proof_revision"] = "b" * 40
        with self.assertRaisesRegex(ValueError, "Conflicting historical run"):
            self.collect()

    def test_mismatched_source_attempt_or_jobs(self):
        for key, bad in (("number", "011"), ("release_commit", "e" * 40),
                         ("workflow", ".github/workflows/other.yml"), ("conclusion", "failure"),
                         ("event", "pull_request"), ("attempt", True), ("run_id", 0),
                         ("successful_jobs", {}), ("successful_jobs", dict.fromkeys(
                             self.record["successful_jobs"], 123))):
            with self.subTest(key=key), patch.dict(self.record, {key: bad}), self.assertRaises(ValueError):
                self.collect()
        self.workflow = self.workflow.replace("Problem 010", "Problem 011")
        with self.assertRaisesRegex(ValueError, "Invalid historical workflow"):
            self.collect()

    def test_seven_groups_on_second_attempt(self):
        tag = "interval-semigroup-chomp-v1.0.1"
        saved = self.saved[tag]
        workflow = self.workflow.replace("Problem 010", "Problem 005").replace(
            "Exact example replay", "Independent game and certificate replay").replace(
            "Clean Lean build and theorem audits", "Lean game and axiom audits (group ${{ matrix.group }})")
        workflow += "".join(f"          - {{group: {g}, games: x}}\n" for g in range(1, 8))
        args = tag, "005", saved["release_commit"], saved
        self.assertEqual(index._observed(*args, workflow), index.PUBLIC + "/actions/runs/48890090688/attempts/2")
        with self.assertRaisesRegex(ValueError, "Different Lean groups"):
            index._observed(*args, workflow.replace("group: 7,", "group: 6,"))
        del saved["successful_jobs"]["Lean game and axiom audits (group 7)"]
        with self.assertRaisesRegex(ValueError, "historical jobs"):
            index._observed(*args, workflow)

    def test_frozen_attempt_and_job_identities(self):
        # An arbitrary positive replacement ID cannot be disproved by the workflow alone.
        self.assertEqual(sha256(json.dumps(self.saved, sort_keys=True).encode()).hexdigest(),
                         "6ed0e032ab6d441a9c54083815632925c38cdcb7cc952b570dba97f87a8ff114")


class RetentionTests(unittest.TestCase):
    def test_superseded_receipt_stays_bound_to_the_committed_history(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            base = root / "docs/verification"
            old = dict(number="034", tag="number-chomp-v1.0.1", release_commit="a"*40,
                       proof_revision="b"*40, pdf_sha256="c"*64, archive={"bytes": 100},
                       published="2026-12-27", release="release", verification="run")
            current = dict(old, tag="number-chomp-v1.0.2", title="Test", contracts={"claims": []},
                           evidence=dict(scope="Test.", outside="None.", build_kind="fresh",
                                         kernel_kind="lean", review_kinds=[], controls_kind="unknown"))
            first = dict(old, tag="number-chomp-v1.0.0")
            receipt = "receipts/" + old["tag"] + ".json"
            path = base / receipt
            path.parent.mkdir(parents=True)
            record = dict(old, schema=1, links={"verification": "run", "release": "release"})
            raw = board.encode(record)
            path.write_bytes(raw)
            saved = dict(old, receipt=receipt, sha256=sha256(raw).hexdigest())
            prior = base / "history.json"
            prior.write_bytes(board.encode(dict(schema=1, editions=[first, saved])))
            for args in (["init", "-q"], ["add", "docs"], ["-c", "user.name=Test", "-c",
                         "user.email=test@example.invalid", "commit", "--no-gpg-sign", "-qm", "First"]):
                subprocess.run(["git", "-C", tmp, "-c", "core.autocrlf=false", *args], check=True)

            def generate():
                versions = [first.copy(), old.copy(), current.copy()]
                with patch.object(board, "history", return_value=versions), \
                     patch.object(board, "assemble", return_value={"034": current}), \
                     patch.object(board, "render", return_value=b"page"):
                    return board.generate(root, {}, [], SimpleNamespace(releases=[]))

            files = generate()
            self.assertEqual(files[path], raw)
            earlier, kept, _ = json.loads(files[prior])["editions"]
            self.assertEqual(earlier, first)
            self.assertEqual(kept, saved)
            for change in (None, dict(record, proof_revision="f"*40),
                           dict(record, links={"release": "release", "verification": "wrong"}),
                           dict(record, scope="a stronger claim")):
                with self.subTest(change=change):
                    if change is None:
                        path.unlink()
                        prior.write_bytes(board.encode(dict(schema=1, editions=[first, old])))
                    else:
                        data = board.encode(change)
                        path.write_bytes(data)
                        revised = dict(saved, sha256=sha256(data).hexdigest())
                        prior.write_bytes(board.encode(dict(schema=1, editions=[first, revised])))
                    with self.assertRaises(ValueError):
                        generate()


if __name__ == "__main__":
    unittest.main()
