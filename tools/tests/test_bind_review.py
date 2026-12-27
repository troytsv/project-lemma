"""Bind paired reviews before site generation, without an existing page or receipt."""
from hashlib import sha256
from pathlib import Path
import sys
from tempfile import TemporaryDirectory
import unittest
from unittest.mock import patch

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "tools/skills/project-lemma-publication/scripts"))
import verification_receipts as receipts
from verification_supplements import attach

TAG = "test-paper-v1.0.1"
COMMIT, PROOF = "a" * 40, "b" * 40
FOLDER = "problems/999-test-paper"
INVENTORY = FOLDER + "/formal/theorem-contracts.json"
DIGEST = sha256(b"claims").hexdigest()
PDF, ZIP = sha256(b"final").hexdigest(), "c" * 64
SUMS = f"{PDF}  {TAG}.pdf\n{ZIP}  {TAG}-sources.zip\n".encode()


class BindingTests(unittest.TestCase):
    def setUp(self):
        work = TemporaryDirectory()
        self.addCleanup(work.cleanup)
        self.root = Path(work.name)
        (self.root / "editions/verification").mkdir(parents=True)
        self.path = self.root / "editions/verification/supplements" / (TAG + ".json")
        self.series = {}
        self.blobs = {COMMIT + ":" + INVENTORY: b"claims", PROOF + ":" + INVENTORY: b"claims",
                      COMMIT + ":" + FOLDER + "/paper/paper.pdf": b"final"}
        self.review = dict(model="Gemini 4 Neon (High)", second_reader="GPT-6.3 Astra",
                           date="2024-02-29", pages=3, continuity="same-pdf",
                           report_sha256="d" * 64, reviewed_pdf_sha256=PDF)
        self.export = dict(pdf_sha256=PDF, review=self.review)
        self.audit = dict(tag=TAG, commit=COMMIT, release=f"{receipts.PUBLIC}/releases/tag/{TAG}",
                          sha256={TAG + ".pdf": PDF, TAG + "-sources.zip": ZIP,
                                  "SHA256SUMS.txt": sha256(SUMS).hexdigest()})

    def git(self, root, *args):
        if args[0] == "rev-parse":
            self.assertEqual(args[-1], f"refs/tags/{TAG}^{{commit}}")
            return COMMIT.encode()
        if args[0] == "ls-tree":
            return b"999-test-paper\n"
        self.assertEqual(args[:2], ("cat-file", "blob"))
        return self.blobs[args[-1]]

    def bind(self):
        self.blobs[COMMIT + ":editions/series.json"] = receipts.encode(self.series)
        (self.root / "editions/series.json").write_bytes(receipts.encode(self.series))
        with patch.object(receipts, "_git", self.git):
            return receipts.bind_review(self.root, TAG, self.export, self.audit)

    def test_exact_edition_and_no_overwrite(self):
        self.assertEqual(self.bind(), self.path)
        paper = dict(tag=TAG, release_commit=COMMIT, proof_revision=COMMIT, pdf_sha256=PDF,
                     archive={"sha256": ZIP}, contracts={"sha256": DIGEST},
                     evidence={"review_kinds": ["external-ai"]})
        attach(self.root, paper, receipts.read_json, receipts.PRIVATE)
        self.assertEqual(paper["supplement"], {"review": self.review})
        self.path.write_bytes(b"other evidence")
        with self.assertRaises(FileExistsError):
            self.bind()
        self.assertEqual(self.path.read_bytes(), b"other evidence")

    def test_edited_pdf_reuses_only_the_exact_proof(self):
        self.review.update(continuity="checked-editorial-edits", reviewed_pdf_sha256="e" * 64)
        self.series[TAG] = dict(proof_revision=PROOF, folder=FOLDER, inventory=INVENTORY,
                                inventory_sha256=DIGEST, pdf_sha256=PDF)
        self.blobs[PROOF + ":" + INVENTORY] = b"changed"
        with self.assertRaises(ValueError):
            self.bind()
        self.blobs[PROOF + ":" + INVENTORY] = b"claims"
        self.export["pdf_sha256"] = "f" * 64
        with self.assertRaises(ValueError):
            self.bind()
        self.export["pdf_sha256"] = PDF
        out = receipts.read_json(self.bind())
        self.assertEqual((out["proof_revision"], out["review"], out["pdf_sha256"]),
                         (PROOF, self.review, PDF))

    def test_wrong_release_or_review_writes_nothing(self):
        for record, key, value in (
            (self.audit, "tag", "other-v1.0.1"), (self.audit, "commit", PROOF),
            (self.audit, "release", "https://example.org"), (self.audit["sha256"], TAG + ".pdf", ZIP),
            (self.audit["sha256"], TAG + "-sources.zip", PDF), (self.review, "pages", True),
            (self.review, "continuity", "checked-editorial-edits"), (self.export, "extra", "omit"),
            (self.review, "reader_notes", "omit"), (self.blobs, COMMIT + ":" + FOLDER + "/paper/paper.pdf", b"x"),
        ):
            with self.subTest(key=key), patch.dict(record, {key: value}), self.assertRaises(ValueError):
                self.bind()
        self.assertFalse(self.path.exists())


if __name__ == "__main__":
    unittest.main()
