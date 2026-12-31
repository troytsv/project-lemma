"""Failure controls for the edition input, local replay and complete site transaction."""
from copy import deepcopy
from hashlib import sha256
import json
import os
from pathlib import Path
import sys
from tempfile import TemporaryDirectory
import unittest
from unittest.mock import patch

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "tools/skills/project-lemma-publication/scripts"))
import catalogue_inputs as capture
from catalogue_check import verify_site
import paper_pages
import public_pages


def release(tag):
    names = (tag + ".pdf", tag + "-sources.zip", "SHA256SUMS.txt")
    return {"tag_name": tag, "draft": False, "prerelease": False, "assets": [
        {"name": name, "state": "uploaded", "digest": "sha256:" + "a" * 64} for name in names]}


class CatalogueTests(unittest.TestCase):
    def test_require_complete_history_not_only_current_versions(self):
        first = release("example-v1.0.0")
        current = release("example-v1.0.1")
        records = [first, current]
        with patch.object(capture.subprocess, "check_output",
                          return_value="example-v1.0.0\nexample-v1.0.1\nunrelated\n"):
            capture.check_release_history(ROOT, records, public_pages.TAG)
            with self.assertRaisesRegex(ValueError, "Missing records"):
                capture.check_release_history(ROOT, [current], public_pages.TAG)
            with self.assertRaisesRegex(ValueError, "Missing records"):
                capture.check_release_history(ROOT, [dict(first, draft=True), current], public_pages.TAG)
            first["assets"].pop()
            with self.assertRaisesRegex(ValueError, "Missing published assets"):
                capture.check_release_history(ROOT, records, public_pages.TAG)

    def test_offline_pin_digest_and_attempt_are_mandatory(self):
        records = [release("example-v1.0.0")]
        key = "runs/73/attempts/2/jobs?per_page=100"
        source = capture.Inputs(records)
        source.actions[key] = {"total_count": 1, "jobs": [{"run_id": 73, "run_attempt": 2}]}
        with TemporaryDirectory() as directory, patch.object(capture, "fetch", side_effect=AssertionError):
            path = Path(directory) / "capture.json"
            digest = source.save(path)
            with self.assertRaises(FileExistsError):
                source.save(path)
            with self.assertRaisesRegex(ValueError, "SHA-256 mismatch"):
                capture.Inputs.read(path, "a" * 64)
            saved = capture.Inputs.read(path, digest)
            self.assertEqual(saved.actions_get(capture.ACTIONS + key), source.actions[key])
            with self.assertRaisesRegex(ValueError, "Missing offline"):
                saved.actions_get(capture.ACTIONS + key.replace("2/jobs", "1/jobs"))
            saved.actions[key]["jobs"][0]["run_attempt"] = 1
            with self.assertRaisesRegex(ValueError, "Wrong run or attempt"):
                saved.actions_get(capture.ACTIONS + key)
            broken = json.loads(path.read_bytes())
            del broken["releases"][0]["assets"][0]["digest"]
            path.write_bytes(json.dumps(broken).encode())
            with self.assertRaisesRegex(ValueError, "digest"):
                capture.Inputs.read(path, sha256(path.read_bytes()).hexdigest())

    def test_pdf_cache_is_bound_to_both_git_and_asset(self):
        with TemporaryDirectory() as directory:
            dest = Path(directory) / "paper.pdf"
            data = b"published"
            dest.write_bytes(data)
            digest = "sha256:" + sha256(data).hexdigest()
            blob = sha256(b"blob 9\0" + data).hexdigest().encode()
            with patch.object(paper_pages, "git", return_value=blob) as lookup:
                self.assertEqual(paper_pages.tagged_pdf(ROOT, "tag:folder", dest, digest), data)
                lookup.assert_called_once_with(ROOT, "rev-parse", "tag:folder/paper/paper.pdf")
                lookup.return_value = b"0" * 64
                with self.assertRaisesRegex(ValueError, "Tagged PDF"):
                    paper_pages.tagged_pdf(ROOT, "tag:folder", dest, digest)
                dest.write_bytes(b"older local edition")
                lookup.return_value = data
                self.assertEqual(paper_pages.tagged_pdf(ROOT, "tag:folder", dest, digest), data)
                lookup.assert_called_with(ROOT, "show", "tag:folder/paper/paper.pdf")

    def test_failed_install_restores_changed_and_new_files(self):
        with TemporaryDirectory() as directory:
            root = Path(directory)
            old, new, last = [root / name for name in ("old", "folder/new", "last")]
            old.write_bytes(b"original")
            last.write_bytes(b"current")
            replace = os.replace
            write = Path.write_bytes
            full = False

            def deny_new_writes(path, data):
                if full:
                    raise OSError("full disk")
                return write(path, data)

            def fail_on_last(source, dest):
                nonlocal full
                if dest == last:
                    full = True
                    raise PermissionError("busy")
                replace(source, dest)

            with patch.object(public_pages.os, "replace", side_effect=fail_on_last), \
                    patch.object(Path, "write_bytes", deny_new_writes):
                with self.assertRaisesRegex(PermissionError, "busy"):
                    public_pages.install(root, {old: b"x", new: b"y", last: b"z"})
            self.assertEqual({p.name: p.read_bytes() for p in root.iterdir()},
                             {"old": b"original", "last": b"current"})

    def test_interrupted_after_replace_and_rollback_interference(self):
        with TemporaryDirectory() as directory:
            root = Path(directory)
            a, b = root / "a", root / "b"
            a.write_bytes(b"original a")
            b.write_bytes(b"original b")
            replace = os.replace

            def interrupt(source, dest):
                replace(source, dest)
                if dest == b and b.read_bytes() == b"new":
                    raise KeyboardInterrupt

            with patch.object(public_pages.os, "replace", side_effect=interrupt):
                with self.assertRaises(KeyboardInterrupt):
                    public_pages.install(root, {a: b"new", b: b"new"})
            self.assertEqual([a.read_bytes(), b.read_bytes()], [b"original a", b"original b"])

            def intervene(source, dest):
                if dest == b:
                    a.write_bytes(b"someone else's edit")
                    raise PermissionError
                replace(source, dest)

            with patch.object(public_pages.os, "replace", side_effect=intervene):
                with self.assertRaisesRegex(RuntimeError, "Rollback incomplete"):
                    public_pages.install(root, {a: b"new", b: b"new"})
            self.assertEqual(a.read_bytes(), b"someone else's edit")
            self.assertEqual(next(root.glob("*-recovery/before/a")).read_bytes(), b"original a")

    def test_search_and_sharing_follow_the_published_catalogue(self):
        docs = ROOT / "docs"
        files = {p: p.read_bytes() for p in docs.rglob("*") if p.is_file()}
        rows = verify_site(docs, files)
        for number, row in rows.items():
            with self.subTest(number=number):
                source = files[docs / "papers" / number / "index.html"]
                self.assertIn(b'property="og:image" content="https://troytsv.github.io/project-lemma/assets/og-card.png"', source)
                self.assertIn(b'name="twitter:card" content="summary_large_image"', source)
                self.assertEqual(source.count(b'name="citation_pdf_url"'), 1)
                self.assertIn(row["article"].encode() + b'paper.pdf"', source)

    def test_reject_stale_previews_and_joined_navigation(self):
        docs = ROOT / "docs"
        files = {p: p.read_bytes() for p in docs.rglob("*") if p.is_file()}
        article = docs / "papers/021/index.html"
        for path, original, broken, reason in (
            (article, b'Project Lemma</a> ', b'Project Lemma</a>', "navigation"),
            (article, b'rel="icon"', b'rel="alternate"', "preview"),
            (article, b'rel="canonical"', b'rel="canonical" href="other"><link rel="canonical"', "canonical"),
            (article, b'#troy-valiyaparampil', b'#someone-else', "mismatch"),
            (docs / "index.html", b'#troy-valiyaparampil', b'#someone-else', "identity"),
            (article, b'property="og:image"', b'property="og:old"', "preview"),
            (article, b'name="twitter:image"', b'name="twitter:old"', "preview"),
            (article, b'name="citation_author"', b'name="other_author"', "mismatch"),
            (docs / "topics/index.html", b'</head>', b'<meta name="citation_title" content="Index"></head>', "citation"),
            (docs / "sitemap.txt", b'/papers/021/', b'/papers/020/', "sitemap"),
            (docs / "sitemap.xml", b'/papers/021/', b'/papers/020/', "sitemap"),
        ):
            with self.subTest(reason=reason, path=path, original=original):
                data = files[path].replace(original, broken, 1)
                self.assertNotEqual(data, files[path])
                with self.assertRaisesRegex(ValueError, reason):
                    verify_site(docs, {**files, path: data})
        with_newline = files[article].replace(b'Project Lemma</a> ', b'Project Lemma</a>\n')
        verify_site(docs, {**files, article: with_newline})

    def test_pending_files_take_precedence_over_good_copies(self):
        docs = ROOT / "docs"
        current = verify_site(docs)
        number = next(iter(current))
        paper = docs / "papers" / number
        page = paper / "index.html"
        before = page.read_bytes()
        build = {f: f.read_bytes() for f in docs.rglob("*") if f.is_file()}
        with self.assertRaisesRegex(ValueError, "Missing generated file"):
            verify_site(docs, {path: data for path, data in build.items() if path != paper / "paper.pdf"})
        with self.assertRaisesRegex(ValueError, "anchor"):
            verify_site(docs, build, readme="[example](https://troytsv.github.io/project-lemma/#missing)")
        catalogue = json.loads((docs / "catalogue.json").read_bytes())
        forged = deepcopy(catalogue)
        forged["papers"][number]["pdf_sha256"] = "0" * 64
        description, = (line for line in before.splitlines() if b'rel="describedby"' in line)
        bad_index = dict(catalogue, verification_index=catalogue["verification_index"].replace("index.", "history."))
        for path, data, reason in (
            (docs / "catalogue.json", json.dumps(bad_index).encode(), "verification index"),
            (page, before.replace(description, description.replace(b".json", b"-old.json")), "verification links"),
            (page, before.replace(description, description * 2), "verification links"),
            (page, before.replace(description, b"") + description, "verification links"),
            (page, before.replace(b'<a href="../../verification/receipts/', b'<a href="../'), "verification links"),
            (page, before.replace(b'id="citation"', b'id="gone"'), "anchor|mismatch"),
            (page, before + b'<a href="index.html#missing">broken</a>', "anchor"),
            (docs / "papers.bib", b"wrong bulk copy", "bibliography"),
            (page, before + b'<a href="../draft-only/">Draft</a>', "destination"),
            (paper / "source.txt", b"file:///private", "Private path"),
            (paper / "citation.bib", b"wrong edition", "citation"),
            (docs / "catalogue.json", json.dumps(forged).encode(), "mismatch"),
        ):
            with self.subTest(reason=reason), self.assertRaisesRegex(ValueError, reason):
                verify_site(docs, {**build, path: data})
        self.assertEqual(before, page.read_bytes())

    def test_skip_old_feature_on_new_release(self):
        self.assertIn('id="main-result"', paper_pages.reading_feature("fifteen-block-maxima-v1.0.0"))
        self.assertEqual(paper_pages.reading_feature("fifteen-block-maxima-v999.1.0"), "")
        self.assertEqual(paper_pages.reading_feature("../fifteen-block-maxima-v1.0.0"), "")
