"""Offline regression tests for the publication workflow. All writes are temporary."""
import hashlib
import io
import json
import os
import shutil
import subprocess
import sys
import tarfile
import tempfile
import unittest
import zipfile
from pathlib import Path


TOOLS = Path(__file__).resolve().parents[1]
SKILL = TOOLS / "skills/project-lemma-publication"
sys.path.insert(0, str(SKILL / "scripts"))
from audit_release import verify_archive
from formal_gate import REQUIRED


class FormalGateTest(unittest.TestCase):
    def setUp(self):
        temp = tempfile.TemporaryDirectory()
        self.addCleanup(temp.cleanup)
        self.repo = Path(temp.name)
        self.inventory = self.repo / "contracts.json"
        self.lean = os.environ.get("PROJECT_LEMMA_TEST_LEAN") or shutil.which("lean")

    def run_gate(self, *args):
        return subprocess.run([sys.executable, "-B", str(SKILL / "scripts/formal_gate.py"),
                               str(self.inventory), "--", *args], cwd=self.repo,
                              capture_output=True, encoding="utf-8",
                              env={**os.environ, "LEAN_PATH": str(self.repo)})

    def write_inventory(self, imports, claims):
        self.inventory.write_text(json.dumps({"imports": imports, "claims": claims}), encoding="utf-8")

    def test_problem_002_rejects_component_only_inventory_and_forged_contract(self):
        problem = "002-cover-40-12-2"
        self.inventory = self.repo / problem / "theorem-contracts.json"
        self.inventory.parent.mkdir()
        required = [{"id": ident, "theorem": f"Proof.result{index}", "type": prop}
                    for index, (ident, prop) in enumerate(REQUIRED[problem].items())]
        for index, claim in enumerate(required):
            with self.subTest(omitted=claim["id"]):
                self.write_inventory(["PublicationSpec"], required[:index] + required[index + 1:])
                result = self.run_gate("missing-executable")
                self.assertNotEqual(result.returncode, 0)
                self.assertIn("required theorem contracts missing", result.stderr)
                self.assertIn(claim["id"], result.stderr)
        self.write_inventory(["PublicationSpec"], [dict(required[0], type="True"), *required[1:]])
        result = self.run_gate("missing-executable")
        self.assertNotEqual(result.returncode, 0)
        self.assertIn("must use the independent proposition PublicationSpec.noFifteen", result.stderr)
        self.write_inventory(["PublicationSpec"], [claim for claim in required
                                                 if claim["id"] != "singleton-low-type"])
        result = self.run_gate("missing-executable")
        self.assertNotEqual(result.returncode, 0)
        self.assertIn("singleton-low-type", result.stderr)

    def test_lean_checks_actual_theorem_type_and_transitive_axioms(self):
        if self.lean is None:
            self.skipTest("provide PROJECT_LEMMA_TEST_LEAN or put the pinned Lean executable on PATH")
        source = self.repo / "Proof.lean"
        source.write_text("""namespace Proof
theorem positive : 2 + 2 = 4 := rfl
theorem wrong : True := trivial
axiom hiddenClaim : 2 + 2 = 4
theorem reliesOnAxiom : 2 + 2 = 4 := hiddenClaim
theorem admitsResult : 2 + 2 = 4 := by sorry
theorem assumesResult (h : 2 + 2 = 4) : 2 + 2 = 4 := h
end Proof
""", encoding="utf-8")
        built = subprocess.run([self.lean, "-o", "Proof.olean", "Proof.lean"], cwd=self.repo,
                               capture_output=True, encoding="utf-8")
        self.assertEqual(built.returncode, 0, built.stdout + built.stderr)
        for name, failure in (("positive", ""), ("wrong", "independently specified proposition"),
                              ("reliesOnAxiom", "disallowed axioms: Proof.hiddenClaim"),
                              ("admitsResult", "disallowed axioms: sorryAx"),
                              ("assumesResult", "independently specified proposition")):
            with self.subTest(theorem=name):
                self.write_inventory(["Proof"], [{"id": "arithmetic", "theorem": f"Proof.{name}",
                                                 "type": "2 + 2 = 4"}])
                result = self.run_gate(self.lean)
                self.assertEqual(result.returncode == 0, not failure, result.stdout + result.stderr)
                self.assertIn(failure or "axiom checks passed", result.stderr if failure else result.stdout)


class PublicationTest(unittest.TestCase):
    def setUp(self):
        temp = tempfile.TemporaryDirectory()
        self.addCleanup(temp.cleanup)
        self.repo = Path(temp.name)
        (self.repo / "problems/001-first").mkdir(parents=True)
        (self.repo / "problems/001-first/witness.txt").write_text("old research")
        (self.repo / "README.md").write_text("# Project\n\n## Research index\n\nOriginal narrative.\n")
        (self.repo / "problems/README.md").write_text(
            "| Problem | Result | Status |\n| --- | --- | --- |\n"
            "| [001 · First](001-first/README.md) | a | published |\n", encoding="utf-8")
        self.name = "002-second"
        self.problem = self.repo / "problems" / self.name
        self.allocate()

    def run_script(self, script, *args, success=True):
        result = subprocess.run([sys.executable, "-B", str(script), *map(str, args)],
                                cwd=self.repo, capture_output=True, text=True)
        self.assertEqual(result.returncode == 0, success, result.stderr)
        return result.stdout

    def allocate(self):
        return self.run_script(SKILL / "scripts/problem.py", "--repo", self.repo,
                               "new", "second", "--title", 'Second "question"')

    def test_scaffold_and_index_replay(self):
        guide = (self.problem / "README.md").read_text(encoding="utf-8")
        for suffix in ("", "paper.pdf", "#verification", "#citation"):
            self.assertIn(f"(https://troytsv.github.io/project-lemma/papers/002/{suffix})", guide)
        paper = self.problem / "paper"
        for target, asset in [("paper.tex", "manuscript.tex"), ("references.bib", "references.bib")]:
            expected = (SKILL / "assets" / asset).read_bytes().replace(b"PAPER_NUMBER", b"002")
            self.assertEqual((paper / target).read_bytes(), expected)
        self.assertIn(r"\newcommand{\PLnumber}{002}", (paper / "paper.tex").read_text(encoding="utf-8"))
        with (paper / "references.bib").open("a", encoding="utf-8") as bibliography:
            bibliography.write("\n@book{fixture, title={Fixture}}\n")
        before = (paper / "references.bib").read_bytes()
        self.assertIn(self.name, self.allocate())
        self.assertEqual((paper / "references.bib").read_bytes(), before)
        self.assertIn("Blocked pending end-to-end verification",
                      (self.problem / "PUBLICATION.md").read_text(encoding="utf-8"))
        self.assertIn(r'Second \"question\"', (self.problem / "CITATION.cff").read_text())
        args = [SKILL / "scripts/problem.py", "--repo", self.repo, "index", self.name,
                "--title", "Second", "--summary", "A result", "--status", "Draft"]
        indexes = [self.repo / "README.md", self.repo / "problems/README.md"]
        self.run_script(*args)
        before = [p.read_bytes() for p in indexes]
        self.run_script(*args)
        self.assertEqual(before, [p.read_bytes() for p in indexes])
        for contents in before:
            self.assertEqual(contents.count(b"002-second/README.md"), 1)
            self.assertIn(b"001-first/README.md", contents)
        self.assertIn(b"Original narrative.", before[0])

    def test_issued_index_links_are_pinned_and_reversible(self):
        args = [SKILL / "scripts/problem.py", "--repo", self.repo, "index", self.name,
                "--title", "Second", "--summary", "A result", "--status"]
        url = "https://github.com/troytsv/project-lemma"
        for version in ("1.0.0", "1.0.1", "1.0.1"):
            self.run_script(*args, f"[v{version}]({url}/releases/tag/second-v{version})")
            for name in ("README.md", "problems/README.md"):
                text = (self.repo / name).read_text(encoding="utf-8")
                self.assertEqual(text.count("002-second/README.md"), 1)
                self.assertIn(f"]({url}/blob/second-v{version}/problems/002-second/README.md)", text)
        self.run_script(*args, "Draft")
        self.assertIn("](problems/002-second/README.md)", (self.repo / "README.md").read_text(encoding="utf-8"))

    def test_recover_uncertain_action(self):
        script = SKILL / "scripts/receipts.py"
        def action(command, *args, success=True):
            return self.run_script(script, self.problem, command, "v1.registry", *args,
                                   success=success)
        self.assertIn("No structured receipt", action("inspect"))
        action("begin", "--evidence", "test scope")
        self.assertIn("Unresolved intent", action("inspect"))
        action("begin", "--evidence", "test scope", success=False)
        for _ in range(2):
            action("finish", "--outcome", "confirmed", "--evidence", "verified test ID")
        action("finish", "--outcome", "rejected", "--evidence", "conflict", success=False)
        self.assertIn("verified test ID", action("inspect"))
        if self.problem.parent.name == "problems":
            current = self.problem.parent.parent / "editions/receipts" / self.problem.name / "v1.registry"
            for name in ("intent.json", "outcome.json"):
                self.assertNotIn(b"\r", (current / name).read_bytes())
            prior = self.problem / "publication-actions" / "v1.registry"
            prior.mkdir(parents=True)
            action("begin", "--evidence", "two locations", success=False)
            prior.rmdir()
            current.rename(prior)
            self.assertIn("verified test ID", action("inspect"))
            action("begin", "--evidence", "legacy exists", success=False)

    def test_package_selected_problem_and_detect_tampering(self):
        (self.repo / "tools").mkdir()
        pack = self.repo / "tools/package_release.py"
        shutil.copyfile(TOOLS / pack.name, pack)
        with (self.problem / "CITATION.cff").open("a", encoding="utf-8") as citation:
            citation.write('\nversion: "1.2.3"\n')
        paper = b"%PDF-test-fixture"
        (self.problem / "paper/paper.pdf").write_bytes(paper)
        def git(*args):
            return subprocess.check_output(["git", "-C", str(self.repo), *args])
        git("init", "-q")
        git("add", ".")
        git("-c", "user.name=Fixture", "-c", "user.email=fixture@example.invalid",
            "-c", "commit.gpgsign=false", "commit", "-qm", "fixture")
        tag = "second-v1.2.3"
        out = self.repo / "build"
        self.run_script(pack, out, "--problem", self.name, "--tag", tag)
        self.run_script(pack, out, "--problem", self.name, "--tag", "second-v1.0.0", success=False)
        for line in (out / "SHA256SUMS.txt").read_text().splitlines():
            digest, name = line.split("  ")
            self.assertEqual(hashlib.sha256((out / name).read_bytes()).hexdigest(), digest)
        bundle = out / (tag + "-sources.zip")
        with zipfile.ZipFile(bundle) as zipped:
            self.assertFalse(any("001-first/" in n for n in zipped.namelist()))
        tree = out / "git.tar"
        git("archive", "--format=tar", "--output", str(tree), "HEAD")
        args = [tree, git("rev-parse", "HEAD").decode().strip(), "problems/" + self.name, tag]
        verify_archive(bundle, *args, paper)
        with self.assertRaisesRegex(ValueError, "PDF differs"):
            verify_archive(bundle, *args, b"wrong paper")
        altered = io.BytesIO(bundle.read_bytes())
        with zipfile.ZipFile(altered, "a") as zipped:
            zipped.writestr("unexpected-file", "oops")
        with self.assertRaisesRegex(ValueError, "file list"):
            verify_archive(altered, *args, paper)

    def test_problem_002_archive_requires_only_the_imported_formal_subtree(self):
        problem = "problems/002-cover-40-12-2"
        prefix = "problems/001-mills-number-14"
        contracts = problem + "/formal/theorem-contracts.json"
        upstream = prefix + "/formal/lean-toolchain"
        commit = "f" * 40
        tag = "cover-v1.2.3"
        paper = b"%PDF-test-fixture"
        paper_path = problem + "/paper/paper.pdf"
        for has_contracts in (False, True):
            with self.subTest(has_contracts=has_contracts):
                files = {paper_path: paper, upstream: b"pinned toolchain",
                         prefix + "/paper/paper.pdf": b"unrelated Problem 001 manuscript"}
                if has_contracts:
                    files[contracts] = b"test marker"
                tree_path = self.repo / "git.tar"
                with tarfile.open(tree_path, "w") as tree:
                    for path, content in files.items():
                        entry = tarfile.TarInfo(path)
                        entry.size = len(content)
                        tree.addfile(entry, io.BytesIO(content))

                def fixture(include_formal):
                    bundle = io.BytesIO()
                    with zipfile.ZipFile(bundle, "w") as zipped:
                        zipped.comment = commit.encode()
                        for path, content in files.items():
                            if path.startswith(problem + "/") or (include_formal and path == upstream):
                                zipped.writestr(tag + "/" + path, content)
                    return bundle

                args = [tree_path, commit, problem, tag, paper]
                verify_archive(fixture(has_contracts), *args)
                with self.assertRaisesRegex(ValueError, "file list"):
                    verify_archive(fixture(not has_contracts), *args)


if __name__ == "__main__":
    unittest.main()
