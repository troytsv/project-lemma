"""Offline checks of the binding between reviews, controls and released statements."""
from hashlib import sha256
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory
import unittest
from unittest.mock import patch

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "tools/skills/project-lemma-publication/scripts"))
import verification_receipts as receipts
import verification_supplements as supplements

TAG = "alpha-v2.0.1"
EDITION, PROOF, COMPARISON = "a" * 40, "b" * 40, "c" * 40
PDF, INVENTORY = "d" * 64, "e" * 64
RUN = receipts.PUBLIC + "/actions/runs/42/attempts/1"
VERIFIED = "https://github.com/PalomarRegistry/PalomarSubmission/actions/runs/53"
ENTRY = "https://palomar-registry.org/entry.html?id=PALOMAR-2024-02-29-4&version=1"
SOLUTION = f"{receipts.PUBLIC}/blob/{COMPARISON}/problems/901-alpha/palomar/Solution.lean"
REVIEW = dict(model="Gemini 4 Neon (High)", second_reader="GPT-6.3 Astra", date="2024-02-29",
              pages=3, reviewed_pdf_sha256=PDF, report_sha256="f" * 64, continuity="same-pdf")
CLAIM = dict(id="upper", theorem="Alpha.upper")
TARGET = dict(line=23, related=["upper"])
COMPARE = dict(comparison_commit=COMPARISON, preflight=RUN, preflight_sha256="1" * 64,
               status="preflight", url=RUN, basis="identical", proof_url=SOLUTION,
               targets={"Alpha.upper": TARGET}, source_tag=TAG, source_commit=EDITION,
               summary="The upper bound uses the original statement.")


class SupplementTests(unittest.TestCase):
    def setUp(self):
        tmp = TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.root = Path(tmp.name)
        self.path = self.root / "editions/verification/supplements" / (TAG + ".json")
        self.path.parent.mkdir(parents=True)
        self.paper = dict(tag=TAG, number="901", release_commit=EDITION, proof_revision=PROOF,
                          archive={"sha256": "2" * 64}, pdf_sha256=PDF,
                          contracts=dict(path="problems/901-alpha/formal/theorem-contracts.json",
                                         sha256=INVENTORY, claims=[CLAIM]),
                          evidence={"review_kinds": ["ai", "external-ai"]})
        self.tags = {TAG: EDITION, "alpha-v2.0.0": PROOF}
        git = patch.object(supplements, "_git", side_effect=self.resolve_tag)
        git.start()
        self.addCleanup(git.stop)

    def resolve_tag(self, root, *args):
        self.assertEqual(root, self.root)
        refs = {f"refs/tags/{tag}^{{commit}}": rev for tag, rev in self.tags.items()}
        if args[-1] not in refs:
            raise subprocess.CalledProcessError(1, args)
        return (refs[args[-1]] + "\n").encode()

    def attach(self, **changes):
        source = {**supplements.binding(self.paper), "review": REVIEW, **changes}
        self.path.write_bytes(receipts.encode(source))
        record = self.paper.copy()
        supplements.attach(self.root, record, receipts.read_json, receipts.PRIVATE)
        return record["supplement"]

    def test_each_release_pin_is_required(self):
        self.assertEqual(self.attach(), {"review": REVIEW})
        for key, other in dict(tag="alpha-v2.0.0", release_commit=PROOF, proof_revision=EDITION,
                               pdf_sha256=INVENTORY, archive_sha256=PDF, contract_sha256=PDF).items():
            with self.subTest(key=key), self.assertRaises(ValueError):
                self.attach(**{key: other})

    def test_external_review_needs_both_readers_and_valid_coverage(self):
        with self.assertRaises(ValueError):
            supplements.attach(self.root, self.paper, receipts.read_json, receipts.PRIVATE)
        earlier = dict(REVIEW, reviewed_pdf_sha256="3" * 64, continuity="checked-editorial-edits")
        self.assertEqual(self.attach(review=earlier)["review"], earlier)
        for edit in (dict(model="Gemini 4 Neon"), dict(second_reader="GPT-6.3"),
                     dict(pages=0), dict(pages=True), dict(pages=1.5), dict(date="2025-02-29"),
                     dict(date="2999-01-01"), dict(report_sha256="f" * 63),
                     dict(continuity="checked-editorial-edits"),
                     dict(reviewed_pdf_sha256=earlier["reviewed_pdf_sha256"])):
            with self.subTest(edit=edit), self.assertRaises(ValueError):
                self.attach(review=dict(REVIEW, **edit))

    def test_comparison_alone_cannot_support_a_review_label(self):
        prior = dict(COMPARE, source_tag="alpha-v2.0.0", source_commit=PROOF, basis="wrapped")
        self.path.write_bytes(receipts.encode(dict(supplements.binding(self.paper), palomar=prior)))
        with self.assertRaises(ValueError):
            supplements.attach(self.root, self.paper, receipts.read_json, receipts.PRIVATE)
        self.paper["evidence"]["review_kinds"] = ["ai"]
        supplements.attach(self.root, self.paper, receipts.read_json, receipts.PRIVATE)
        self.assertEqual(self.paper["supplement"], {"palomar": dict(prior, count=1)})

    def test_comparison_source_must_resolve_to_the_recorded_commit(self):
        prior = dict(COMPARE, source_tag="alpha-v2.0.0", source_commit="3" * 40)
        self.tags[prior["source_tag"]] = prior["source_commit"]
        self.assertEqual(self.attach(palomar=prior)["palomar"], dict(prior, count=1))
        self.tags["alpha-v1.0.0"] = "1" * 40
        for edit in (dict(source_commit=EDITION), dict(source_commit=PROOF),
                     dict(source_tag="alpha-v1.0.0"), dict(source_tag="alpha-v1.0.9")):
            with self.subTest(edit=edit), self.assertRaises(ValueError):
                self.attach(palomar=dict(prior, **edit))
        self.tags[TAG] = PROOF
        with self.assertRaises(ValueError):
            self.attach(palomar=COMPARE)

    def test_one_comparison_keeps_one_source_across_editions(self):
        prior = dict(COMPARE, source_tag="alpha-v2.0.0", source_commit=PROOF)
        old = dict(self.paper, tag=prior["source_tag"], release_commit=PROOF)
        path = self.path.with_name(old["tag"] + ".json")
        path.write_bytes(receipts.encode(dict(supplements.binding(old), palomar=prior)))
        self.assertEqual(self.attach(palomar=prior)["palomar"], dict(prior, count=1))
        self.tags["alpha-v1.0.0"] = PROOF
        for comparison in (COMPARE, dict(prior, source_tag="alpha-v1.0.0")):
            with self.subTest(tag=comparison["source_tag"]), self.assertRaises(ValueError):
                self.attach(palomar=comparison)
        self.tags[old["tag"]] = EDITION
        with self.assertRaises(ValueError):
            self.attach(palomar=dict(prior, source_commit=EDITION))
        self.tags[old["tag"]] = PROOF
        other = dict(COMPARE, comparison_commit="2" * 40,
                     proof_url=SOLUTION.replace(COMPARISON, "2" * 40))
        self.assertEqual(self.attach(palomar=other)["palomar"], dict(other, count=1))

    def test_status_requires_its_own_kind_of_evidence(self):
        states = dict(preflight=RUN, verified=VERIFIED, registered=ENTRY)
        for status, link in states.items():
            match = self.attach(palomar=dict(COMPARE, status=status, url=link))["palomar"]
            self.assertEqual((match["status"], match["url"], match["count"]), (status, link, 1))
            for other in set(states.values()) - {link}:
                with self.subTest(status=status, other=other), self.assertRaises(ValueError):
                    self.attach(palomar=dict(COMPARE, status=status, url=other))

    def test_comparison_rejects_other_sources_or_targets(self):
        for edit in (dict(source_tag="beta-v2.0.1"), dict(source_commit=PROOF),
                     dict(proof_url=SOLUTION.replace(COMPARISON, EDITION)),
                     dict(proof_url=SOLUTION.replace("901-alpha", "902-beta")),
                     dict(proof_url=SOLUTION.replace("Solution.lean", "Challenge.lean")),
                     dict(summary="See file:///draft.txt"), dict(preflight_sha256="unknown"),
                     dict(url=RUN.replace("42", "43")), dict(targets={}),
                     dict(targets={"X": TARGET, "Y": TARGET}),
                     dict(targets={"X": dict(TARGET, related=["lower"])}),
                     dict(targets={"X": dict(TARGET, line=True)})):
            with self.subTest(edit=edit), self.assertRaises(ValueError):
                self.attach(palomar=dict(COMPARE, **edit))

    def test_service_links_use_ascii_ids_and_calendar_dates(self):
        for status, url in (("registered", ENTRY.replace("2024", "2025")),
                            ("registered", ENTRY + "&version=2"),
                            ("verified", VERIFIED.replace("53", "5\uff13")),
                            ("verified", VERIFIED + "/other"),
                            ("preflight", RUN.replace("42", "0"))):
            data = dict(COMPARE, status=status, url=url)
            if status == "preflight":
                data["preflight"] = url
            with self.subTest(url=url), self.assertRaises(ValueError):
                self.attach(palomar=data)

    def test_assessment_links_cannot_weaken_service_evidence(self):
        primary = f"{receipts.PUBLIC}/blob/{EDITION}/problems/901-alpha/README.md"
        note = dict.fromkeys(receipts.PROSE, "Public evidence.")
        note.update(tag=TAG, contract_sha256=INVENTORY, kernel_kind="lean", build_kind="fresh",
                    controls_kind="unknown", control_count=None, review_kinds=["ai"])

        def validate(url):
            receipts.validate_note(dict(note, sources=[primary, url]), TAG, INVENTORY, False)

        for url in (ENTRY, RUN):
            validate(url)
        for url in (RUN.replace("42", "0"), RUN.replace("attempts/1", "attempts/0"),
                    ENTRY.replace("2024-02-29", "---"), ENTRY.replace("version=1", "version=0")):
            with self.subTest(url=url), self.assertRaises(ValueError):
                validate(url)

    def controls(self, schema=2, **changes):
        folder = self.root / supplements.TESTS
        folder.mkdir(parents=True, exist_ok=True)
        pin = dict(tag=TAG, proof=PROOF, contracts_sha256=INVENTORY, pdf_sha256=PDF, archive_sha256="2" * 64)
        pins = receipts.encode({"papers": {"901": pin}})
        digests = {}
        for name, content in (("check.py", b"pass\n"), ("pins.json", pins), ("changes.json", b"[]\n")):
            (folder / name).write_bytes(content)
            digests[name] = sha256(content).hexdigest()
        batch = dict(tag=TAG, proof_revision=PROOF, checked_utc="2024-03-01T00:00:00+00:00",
                     original_matches=1, changes_rejected=1, batches=[{"checks": [CLAIM]}])
        batch.update(changes)
        raw = receipts.encode(dict(schema=schema, inputs_sha256=digests, verified={"901": batch}))
        (folder / "results.json").write_bytes(raw)
        approved = patch.multiple(supplements, TESTS_SHA256=sha256(raw).hexdigest(), _git=lambda *args: raw)
        approved.start()
        self.addCleanup(approved.stop)
        return dict(commit=COMPARISON, results_sha256=sha256(raw).hexdigest())

    def test_control_inputs_and_results_are_pinned(self):
        evidence = self.controls()
        self.assertEqual(self.attach(controls=evidence)["controls"]["count"], 1)
        for filename in ("check.py", "pins.json", "changes.json", "results.json"):
            path = self.root / supplements.TESTS / filename
            original = path.read_bytes()
            path.write_bytes(original + b" ")
            with self.subTest(filename=filename), self.assertRaises(ValueError):
                self.attach(controls=evidence)
            path.write_bytes(original)

    def test_matching_digest_alone_cannot_certify_another_statement(self):
        wrong = dict(CLAIM, theorem="Alpha.lower")
        for edit in (dict(proof_revision=EDITION), dict(tag="beta-v2.0.1"), dict(tag="alpha-v2.0.0"),
                     dict(schema=1), dict(schema=True),
                     dict(original_matches=True), dict(changes_rejected=True), dict(changes_rejected=2),
                     dict(checked_utc="2024-03-01-not-a-timestamp"), dict(checked_utc="2999-01-01T00:00:00Z"),
                     dict(checked_utc="2024-03-01T00:00:00+01:00"), dict(batches=[{"checks": [wrong]}])):
            evidence = self.controls(**edit)
            with self.subTest(edit=edit), self.assertRaises(ValueError):
                self.attach(controls=evidence)

    @patch.object(supplements, "_git")
    def test_dated_statements_use_the_tested_edition(self, git):
        raw = (ROOT / supplements.TESTS / "results.json").read_bytes()
        git.return_value = raw
        evidence = dict(commit=COMPARISON, results_sha256=sha256(raw).hexdigest())

        def check(paper):
            return supplements.controls(ROOT, evidence, paper, receipts.read_json)

        for tag, count in (("four-point-restricted-sums-v1.0.5", 3), ("nut-graphs-order-19n-v1.0.5", 5),
                           ("zebra-paths-v1.0.5", 4), ("latin-rectangle-imbalance-v1.0.4", 2),
                           ("simple-four-design-v1.0.5", 14)):
            paper = receipts.read_json(ROOT / "docs/verification/receipts" / (tag + ".json"))
            record = check(paper)
            self.assertEqual((record["tested_tag"], record["count"]), (tag, count))
            revised = dict(paper, tag=tag.rsplit("-v", 1)[0] + "-v2.1.0", pdf_sha256=PDF)
            self.assertEqual(check(revised)["tested_tag"], tag)
            for edit in (dict(pdf_sha256=PDF), dict(proof_revision=PROOF),
                         dict(contracts=dict(paper["contracts"], sha256=INVENTORY)),
                         dict(contracts=dict(paper["contracts"], additional=[{}]))):
                with self.subTest(tag=tag, field=next(iter(edit))), self.assertRaises(ValueError):
                    check(dict(paper, **edit))

        git.assert_called_with(ROOT, "cat-file", "blob", f"{COMPARISON}:{supplements.TESTS}/results.json")
        git.return_value = b'{"pending":{"012":{}}}'
        with self.assertRaises(ValueError):
            check(paper)

        source = ROOT / supplements.TESTS
        path = self.root / supplements.TESTS
        path.mkdir(parents=True)
        for name in ("check.py", "pins.json", "changes.json"):
            (path / name).write_bytes((source / name).read_bytes())
        for number in ("012", "003"):
            wrong = receipts.read_json(source / "results.json")
            if number == "012":
                del wrong["verified"]["012"]
            else:
                wrong["verified"]["003"]["batches"][0]["checks"][0]["changed_sha256"] = "0" * 64
            stale = receipts.encode(wrong)
            git.return_value = stale
            evidence["results_sha256"] = sha256(stale).hexdigest()
            (path / "results.json").write_bytes(stale)
            with self.subTest(changed=number), self.assertRaisesRegex(ValueError, "receipt mismatch"):
                supplements.controls(self.root, evidence, paper, receipts.read_json)


if __name__ == "__main__":
    unittest.main()
