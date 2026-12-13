"""Exercise source selection and the independent release audit without Git or network access."""
import io
from pathlib import Path
import sys
import tarfile
import tempfile
import unittest
import zipfile

TOOLS = Path(__file__).resolve().parents[1]
sys.path[:0] = [str(TOOLS), str(TOOLS / "skills/project-lemma-publication/scripts")]
from package_release import source_files
from audit_release import verify_archive


MARKER = "tools/archive-scope.json"
UPSTREAM = "problems/001-mills-number-14/formal/"
PINS = {UPSTREAM + f for f in ("lean-toolchain", "lakefile.toml", "lake-manifest.json")}
SUPPLEMENT = {"docs/papers/002/" + f for f in ("Statement.lean", "proof-map.tex", "proof-map.pdf")}
GUIDE = "problems/011-two-row-latin-imbalance/README.md"
OTHER = "problems/017-mills-14-extremizers/README.md"


class ArchiveScope(unittest.TestCase):
    def setUp(self):
        temp = tempfile.TemporaryDirectory()
        self.addCleanup(temp.cleanup)
        self.tree = Path(temp.name) / "tree.tar"
        self.inputs = {path: path.encode() for path in PINS | SUPPLEMENT}
        self.inputs.update({
            MARKER: (TOOLS / "archive-scope.json").read_bytes(),
            "LICENSE": b"license", "LICENSING.md": b"terms", "problems/README.md": b"index",
            "tools/helper.py": b"shared", "docs/papers/019/paper.pdf": b"site PDF",
            "docs/papers/002/index.html": b"site", UPSTREAM + "L14/Proof.lean": b"lemma",
            GUIDE: b"[indirect](../017-mills-14-extremizers/README.md)", OTHER: b"unrelated",
            "problems/011-two-row-latin-imbalance/Statement.lean": b"other statement",
        })

    def select(self, problem):
        self.inputs.update({problem + "/paper/paper.pdf": b"paper", problem + "/formal/Proof.lean": b"proof"})
        with tarfile.open(self.tree, "w") as tree:
            for path, data in self.inputs.items():
                info = tarfile.TarInfo(path)
                info.size = len(data)
                tree.addfile(info, io.BytesIO(data))
        with tarfile.open(self.tree) as tree:
            return source_files(tree, problem)

    def audit(self, problem, files):
        data = io.BytesIO()
        with zipfile.ZipFile(data, "w") as bundle:
            bundle.comment = b"revision"
            for path, contents in files.items():
                bundle.writestr("tag/" + path, contents)
        verify_archive(data, self.tree, "revision", problem, "tag", b"paper")

    def test_legacy_ignores_checkout_marker(self):
        problem = "problems/019-six-point-reflections"
        del self.inputs[MARKER]
        files = self.select(problem)
        self.assertIn("docs/papers/019/paper.pdf", files)
        self.assertTrue(SUPPLEMENT <= files.keys())
        self.audit(problem, files)

    def test_direct_guide_and_pins_only(self):
        problem = "problems/009-zebra-paths"
        self.inputs[problem + "/guide/notes.md"] = (
            b"[read](../../011-two-row-latin-imbalance/README.md#proof) "
            b"[other](../../011-two-row-latin-imbalance/Statement.lean)")
        files = self.select(problem)
        expected = PINS | {MARKER, GUIDE, "tools/helper.py", "LICENSE", "LICENSING.md", "problems/README.md",
                           problem + "/guide/notes.md", problem + "/paper/paper.pdf", problem + "/formal/Proof.lean"}
        self.assertEqual(expected, files.keys())
        self.audit(problem, files)
        for path in self.inputs:
            altered = files.copy()
            if path in files:
                del altered[path]
            else:
                altered[path] = self.inputs[path]
            with self.subTest(path=path), self.assertRaisesRegex(ValueError, "file list"):
                self.audit(problem, altered)

    def test_002_retains_original_statement_and_imports(self):
        problem = "problems/002-cover-40-12-2"
        self.inputs[problem + "/formal/theorem-contracts.json"] = b"contracts"
        files = self.select(problem)
        self.assertTrue(PINS | SUPPLEMENT | {UPSTREAM + "L14/Proof.lean"} <= files.keys())
        self.assertNotIn("docs/papers/002/index.html", files)
        self.audit(problem, files)
        del files["docs/papers/002/Statement.lean"]
        with self.assertRaisesRegex(ValueError, "file list"):
            self.audit(problem, files)

    def test_unknown_or_expanded_policy_fails_closed(self):
        problem = "problems/019-six-point-reflections"
        files = self.select(problem)
        for raw in (b'{"version":3}', b'{"version":2,"include":["problems/**"]}'):
            self.inputs[MARKER] = raw
            with self.assertRaisesRegex(ValueError, "unknown release archive scope"):
                self.select(problem)
            with self.assertRaisesRegex(ValueError, "unknown release archive scope"):
                self.audit(problem, files)


if __name__ == "__main__":
    unittest.main()
