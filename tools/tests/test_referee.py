"""Check referee source coverage and exercise Lean controls when it is installed."""

import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile
import unittest


sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "skills/project-lemma-publication/scripts"))
from referee import audit_modules, module_sources, parse_axiom_reports, run_lean, source_has_sorry
from referee_statements import ROOT, check_statement


class RefereeTest(unittest.TestCase):
    def test_every_numbered_problem_has_the_exact_statement(self):
        problems = list((ROOT / "problems").glob("[0-9][0-9][0-9]-*"))
        self.assertGreaterEqual(len(problems), 18)
        for problem in problems:
            with self.subTest(problem=problem.name):
                statement, _, claims = check_statement(problem)
                self.assertFalse(source_has_sorry(statement.read_text(encoding="utf-8")))
                self.assertGreater(len(claims), 0)

    def test_comments_strings_and_admit_binder_are_not_placeholders(self):
        self.assertFalse(source_has_sorry('def label (admit : Nat) := "sorry" -- sorry\n'
                                         '/- " comment -/ /- /- sorry -/ sorry -/'))
        self.assertTrue(source_has_sorry('/- skip -/ theorem p : True := by sorry'))
        self.assertTrue(source_has_sorry("def x := Lean.mkConst `sorry"))

    def test_legacy_exercise_is_not_a_proof_module(self):
        paper, = (ROOT / "problems").glob("001-*")
        self.assertNotIn("Challenge", module_sources(paper))
        self.assertIn("Solution", module_sources(paper))

    def test_vendored_sources_follow_replay_module_names(self):
        for number, vendor, stem in [("011", "upstream010", "Rectangle"),
                                     ("014", "upstream007", "Specification")]:
            with self.subTest(paper=number):
                paper, = (ROOT / "problems").glob(f"{number}-*")
                self.assertEqual(module_sources(paper)[stem],
                                 paper / "formal" / vendor / f"{stem}.lean")

    def test_missing_compiled_coverage_fails_closed(self):
        with tempfile.TemporaryDirectory() as temp:
            source = Path(temp) / "Missing.lean"
            with self.assertRaisesRegex(ValueError, "missing compiled module Missing"):
                audit_modules({"Missing": source}, ["missing-executable"], build_dir=source.parent)

    def test_wrapped_axiom_report_rejects_duplicates_and_unexpected_axioms(self):
        wrapped = "'Theorem' depends on axioms: [Classical.choice,\n  Quot.sound,\n  propext]\n"
        self.assertEqual(parse_axiom_reports(wrapped),
                         {"Theorem": {"Classical.choice", "Quot.sound", "propext"}})
        self.assertEqual(parse_axiom_reports(wrapped.replace(": [", ":\n  [")),
                         parse_axiom_reports(wrapped))
        with self.assertRaisesRegex(ValueError, "duplicate axiom report for Theorem"):
            parse_axiom_reports(wrapped + "'Theorem' does not depend on any axioms\n")
        with self.assertRaisesRegex(ValueError, "disallowed axioms sorryAx"):
            parse_axiom_reports(wrapped.replace("propext", "sorryAx"))

    def test_kernel_detects_unused_private_axiom_and_admission(self):
        lean = os.environ.get("PROJECT_LEMMA_TEST_LEAN") or shutil.which("lean")
        if not lean:
            self.skipTest("provide PROJECT_LEMMA_TEST_LEAN to exercise the kernel")
        with tempfile.TemporaryDirectory() as temp:
            build = Path(temp)
            env = dict(os.environ, LEAN_PATH=temp)
            theorem = "public theorem example_ok : True := trivial\n"
            controls = [
                ("Clean", theorem, None),
                ("Axiom", theorem + "private axiom hidden : False\n", "disallowed axioms.*hidden"),
                ("Hole", theorem + "private theorem hole : False := by admit\n", "disallowed axioms.*sorryAx"),
            ]
            for name, body, expected in controls:
                with self.subTest(module=name):
                    src = build / (name + ".lean")
                    src.write_text("module\npublic import Lean\n" + body, encoding="utf-8")
                    subprocess.run([lean, "-o", name + ".olean", src.name], cwd=build, env=env,
                                   check=True, capture_output=True)
                    if expected:
                        with self.assertRaisesRegex(ValueError, expected):
                            audit_modules({name: src}, [lean], build_dir=build, env=env)
                    else:
                        audit_modules({name: src}, [lean], build_dir=build, env=env)
            with self.assertRaisesRegex(ValueError, "excluded exercise imported"):
                from referee import audit_source
                run_lean([lean], audit_source(["Clean"], ["Clean"]), env=env)
            (build / "Clean.olean.private").unlink()
            with self.assertRaisesRegex(ValueError, "missing private kernel data for Clean"):
                audit_modules({"Clean": build / "Clean.lean"}, [lean], build_dir=build, env=env)
            long_name = "SparseCritical.prime_reflection_expansion_of_integerFreimanThree"
            wrapped = run_lean([lean], f"""\
import Lean

theorem {long_name} :
    ((True ↔ True) → True = True) ∧ (∀ p : Prop, p ∨ ¬p) ∧
    (∀ x : Nat, Quot.mk (fun _ _ : Nat => True) x = Quot.mk (fun _ _ : Nat => True) x) :=
  ⟨propext, Classical.em, fun _ => Quot.sound trivial⟩
#print axioms {long_name}
""", env=env)
            self.assertRegex(wrapped, r"axioms:(?:[ \t]*\n[ \t]*\[| \[[^\]]*\n[^\]]*\])")
            self.assertEqual(parse_axiom_reports(wrapped),
                             {long_name: {"Classical.choice", "Quot.sound", "propext"}})


if __name__ == "__main__":
    unittest.main()
