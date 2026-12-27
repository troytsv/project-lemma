"""Check the release projection without a network connection, release ZIP or Lean."""
from copy import deepcopy
from hashlib import sha256
import json
from pathlib import Path
import sys
import unittest
from unittest.mock import patch

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "tools/skills/project-lemma-publication/scripts"))
import verification_material as vm


class Material(unittest.TestCase):
    def setUp(self):
        tag, rev = "example-v1.0.0", "a" * 40
        folder = "problems/999-example"
        download = f"{vm.PUBLIC}/releases/download/{tag}/{tag}"
        self.paper = {
            "number": "999", "title": "Example", "version": "1.0.0", "tag": tag,
            "release_commit": rev, "proof_revision": rev, "article": vm.SITE + "papers/999/",
            "release": f"{vm.PUBLIC}/releases/tag/{tag}", "pdf": download + ".pdf",
            "pdf_sha256": sha256(b"%PDF-example").hexdigest(),
            "statement": f"{vm.PUBLIC}/blob/{rev}/{folder}/Statement.lean",
            "proof": f"{vm.PUBLIC}/tree/{tag}/{folder}/formal",
            "verification": f"{vm.PUBLIC}/actions/runs/1/attempts/1",
            "archive": {"url": download + "-sources.zip", "bytes": 998, "sha256": "b" * 64},
        }
        self.claim = {"id": "one", "theorem": "Example.one", "type": "∀ x : Nat, x = x"}
        self.contracts = folder + "/formal/theorem-contracts.json"
        self.lake = folder + "/formal/lake-manifest.json"
        self.files = {
            vm.SERIES: b"{}",
            folder + "/CITATION.cff": b'title: "Example"\nversion: 1.0.0\n',
            folder + "/paper/paper.pdf": b"%PDF-example",
            folder + "/formal/lean-toolchain": b"leanprover/lean4:v4.36.0\n",
            self.contracts: json.dumps({"imports": ["Example"], "claims": [self.claim]}).encode(),
        }
        self.listed = b""
        git = patch.object(vm.subprocess, "check_output", side_effect=self.git)
        git.start()
        self.addCleanup(git.stop)

    def git(self, args, *, env, input=None):
        self.assertEqual(env["GIT_NO_LAZY_FETCH"], "1")
        self.assertEqual(env["GIT_ALLOW_PROTOCOL"], "")
        if "ls-tree" in args:
            if args[-1].endswith("/formal/checks/"):
                return "".join(s+"\n" for s in self.files if s.startswith(args[-1])).encode()
            self.assertEqual(args[-1], self.lake)
            return self.listed
        self.assertEqual(args[-2:], ["cat-file", "--batch"])
        requests = input.decode().splitlines()
        self.assertEqual(requests[0], "refs/tags/example-v1.0.0^{commit}")
        result = [b"a" * 40 + b" commit 0\n\n"]
        for request in requests[1:]:
            rev, path = request.split(":", 1)
            if path not in self.files:
                result.append(request.encode() + b" missing\n")
                continue
            raw = self.files[path]
            if rev == "f" * 40 and path == self.contracts:
                raw += b" "
            result.append(b"c" * 40 + f" blob {len(raw)}\n".encode() + raw + b"\n")
        return b"".join(result)

    def test_inventory_and_missing_manifest(self):
        original = deepcopy(self.paper)
        row = vm.material(ROOT, self.paper)
        self.assertEqual(self.paper, original)
        self.assertEqual(row["contracts"]["claims"], [self.claim])
        self.assertEqual(row["contracts"]["sha256"], sha256(self.files[self.contracts]).hexdigest())
        self.assertEqual(row["pins"]["mathlib"],
                         {"revision": None, "reason": "No Lake manifest at " + self.lake})
        self.listed = b"100644 blob present"
        with self.assertRaisesRegex(ValueError, "Missing Git object"):
            vm.material(ROOT, self.paper)

    def test_ambiguous_or_incomplete_mathlib(self):
        package = {"name": "mathlib", "rev": "d" * 40, "inputRev": "v4.36.0",
                   "url": "https://github.com/leanprover-community/mathlib4.git"}
        self.files[self.lake] = json.dumps({"packages": [package]}).encode()
        self.assertEqual(vm.material(ROOT, self.paper)["pins"]["mathlib"]["revision"], package["rev"])
        for packages in ([], [package, package], [dict(package, rev="main")], [dict(package, url="")]):
            self.files[self.lake] = json.dumps({"packages": packages}).encode()
            with self.subTest(packages=packages), self.assertRaises(ValueError):
                vm.material(ROOT, self.paper)

    def test_archive_and_evidence_mismatches(self):
        a = self.paper["archive"]
        for changes in ({"archive": {}}, {"archive": dict(a, bytes=True)}, {"archive": dict(a, sha256="")},
                        {"archive": dict(a, url=self.paper["pdf"])}, {"title": "Other"},
                        {"pdf_sha256": "0" * 64}, {"statement": self.paper["article"]},
                        {"proof_revision": "f" * 40}, {"release_commit": "e" * 40}):
            with self.subTest(changes=changes), self.assertRaises(ValueError):
                vm.material(ROOT, dict(self.paper, **changes))

    def test_additional_gate_requires_positive_pinned_distinct_targets(self):
        prefix = "problems/999-example/formal/"
        spec = "checks/rows/spec.json"
        proof_map = prefix + "proof-map.json"
        row = {"id": "two", "theorem": "Example.two", "type": "True"}

        def prepare(claim):
            data = json.dumps({"imports": ["Rows"], "claims": [claim]}).encode()
            self.files[prefix + spec] = data
            # A damaged proposition and extra level comparisons are not new statements.
            self.files[prefix + "checks/rows/changed.json"] = b"{}"
            group = {"imports": ["Rows"], "programs": {
                "Gate": {"reports": {claim["theorem"]: [], "Expected0": []}},
                "EveryLevel": {"reports": {claim["theorem"]: []}}}}
            self.files[proof_map] = json.dumps({"files": {spec: sha256(data).hexdigest()},
                                                "checks": {"rows": group}}).encode()

        prepare(row)
        result = vm.material(ROOT, self.paper)
        aux, = result["contracts"]["additional"]
        self.assertEqual(aux["claims"], [row])
        self.assertEqual(aux["path"], prefix + spec)
        self.assertTrue(aux["url"].endswith("/" + ("a"*40) + "/" + prefix + spec))
        self.files[prefix + spec] += b" "
        with self.assertRaisesRegex(ValueError, "Unpinned"):
            vm.material(ROOT, self.paper)
        prepare(row)
        self.files[proof_map] = self.files[proof_map].replace(b"Example.two", b"Example.other")
        with self.assertRaisesRegex(ValueError, "gate"):
            vm.material(ROOT, self.paper)
        for bad in [dict(row, theorem=self.claim["theorem"]), dict(row, id=self.claim["id"])]:
            prepare(bad)
            with self.assertRaisesRegex(ValueError, "Repeated"):
                vm.material(ROOT, self.paper)

    def test_duplicate_and_missing_contract_fields(self):
        for claims in ([self.claim, self.claim], [dict(self.claim, type="")]):
            self.files[self.contracts] = json.dumps({"imports": ["Example"], "claims": claims}).encode()
            with self.subTest(claims=claims), self.assertRaises(ValueError):
                vm.material(ROOT, self.paper)
        self.files[self.contracts] = b'{"claims":[],"claims":[]}'
        with self.assertRaisesRegex(ValueError, "Duplicate JSON key"):
            vm.material(ROOT, self.paper)
        del self.files[self.contracts]
        with self.assertRaisesRegex(ValueError, "Missing tagged input"):
            vm.material(ROOT, self.paper)


if __name__ == "__main__":
    unittest.main()
