"""Read the rendered edition data independently of the site builder."""
from hashlib import sha256
import html
import json
from pathlib import Path
import re
import sys
import tempfile
import unittest
from unittest.mock import patch
from urllib.parse import urljoin
from xml.etree import ElementTree


ROOT = Path(__file__).resolve().parents[2]
DOCS = ROOT / "docs"
SITE = "https://troytsv.github.io/project-lemma/"
BOARD = SITE + "verification/"
sys.path.insert(0, str(ROOT / "tools"))
import check_delivery as delivery


class VerificationDelivery(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.docs = Path(tmp.name)
        self.board = self.docs / "verification"
        (self.board / "receipts").mkdir(parents=True)
        self.page = self.board / "index.html"
        self.page.write_bytes(f'<link rel="canonical" href="{BOARD}">'.encode())
        (self.board / "filter.js").write_bytes(b"filter()")
        (self.board / "register.css").write_bytes(b"main {}")
        tag = "example-v1.0.2"
        links = dict(article=SITE + "papers/019/", release=delivery.PUBLIC + "/releases/tag/" + tag,
                     pdf=f"{delivery.PUBLIC}/releases/download/{tag}/{tag}.pdf",
                     proof=delivery.PUBLIC + "/tree/" + tag + "/formal",
                     statement=delivery.PUBLIC + "/blob/" + tag + "/Statement.lean",
                     verification=delivery.PUBLIC + "/actions/runs/7/attempts/1")
        row = dict(tag=tag, release_commit="a" * 40, proof_revision="b" * 40, title="Example",
                   published="2026-12-21", pdf_sha256="c" * 64, **links)
        self.rows = {"019": row}
        self.record = dict(schema=1, number="019", tag=tag, title=row["title"], published=row["published"],
                           release_commit=row["release_commit"], proof_revision=row["proof_revision"],
                           pdf_sha256=row["pdf_sha256"], archive={"sha256": "d" * 64},
                           links=links, contracts={"claims": [{"id": "one", "theorem": "One"}]})
        self.path = "receipts/" + tag + ".json"
        self.receipt = self.board / self.path
        self.index = self.board / "index.json"
        self.history = self.board / "history.json"
        old = "example-v1.0.0"
        self.older = dict(number="019", tag=old, release_commit="e" * 40, published="2026-11-24",
                          proof_revision=None, verification=None, pdf_sha256="f" * 64,
                          release=delivery.PUBLIC + "/releases/tag/" + old,
                          archive={"bytes": 31, "sha256": "0" * 64,
                                   "url": f"{delivery.PUBLIC}/releases/download/{old}/{old}-sources.zip"})
        self.write(self.record)

    def write(self, record, **changes):
        raw = json.dumps(record).encode()
        self.receipt.write_bytes(raw)
        common = dict(number="019", receipt=self.path, sha256=sha256(raw).hexdigest())
        row = self.rows["019"]
        self.edition = dict(**common, **row, archive=self.record["archive"])
        self.entry = dict(**common, tag=row["tag"], title=row["title"], statements=1,
                          release_commit=row["release_commit"], proof_revision=row["proof_revision"]) | changes
        self.publish([self.older, self.edition])

    def publish(self, editions, **changes):
        raw = json.dumps(dict(schema=1, editions=editions)).encode()
        self.history.write_bytes(raw)
        summary = dict(schema=1, papers=[self.entry], history="history.json", history_sha256=sha256(raw).hexdigest())
        self.index.write_bytes(json.dumps(summary | changes).encode())

    def test_count_positive_statements_across_inventories_once(self):
        second = {"id": "two", "theorem": "Two"}
        self.record["contracts"]["additional"] = [{"claims": [second]}]
        self.write(self.record, statements=2)
        delivery.verify_dashboard(self.docs, self.rows)
        self.write(self.record, statements=1)
        with self.assertRaisesRegex(ValueError, "statement count"):
            delivery.verify_dashboard(self.docs, self.rows)
        second["theorem"] = "One"
        self.write(self.record, statements=2)
        with self.assertRaisesRegex(ValueError, "repeated target"):
            delivery.verify_dashboard(self.docs, self.rows)

    def test_current_index_and_revision_binding(self):
        (self.board / "receipts/example-v1.0.1.json").write_bytes(b"{}")
        delivery.verify_dashboard(self.docs, self.rows)
        for schema, papers in ((True, [self.entry]), (1, []), (1, [self.entry, self.entry])):
            self.publish([self.older, self.edition], schema=schema, papers=papers)
            with self.subTest(schema=schema, papers=len(papers)), self.assertRaises(ValueError):
                delivery.verify_dashboard(self.docs, self.rows)
        for field, value in (("number", "018"), ("tag", "example-v1.0.1"),
                             ("receipt", "receipts/../" + self.path), ("sha256", "0" * 64),
                             ("release_commit", "b" * 40), ("proof_revision", "a" * 40),
                             ("title", "Other"), ("statements", 2)):
            self.write(self.record, **{field: value})
            with self.subTest(index=field), self.assertRaises(ValueError):
                delivery.verify_dashboard(self.docs, self.rows)
        for field, value in (("schema", 2), ("number", "018"), ("tag", "example-v1.0.1"),
                             ("release_commit", "b" * 40), ("proof_revision", "a" * 40),
                             ("links", self.record["links"] | {"statement": SITE}),
                             ("contracts", None)):
            self.write(self.record | {field: value})
            with self.subTest(receipt=field), self.assertRaises(ValueError):
                delivery.verify_dashboard(self.docs, self.rows)
        self.write(self.record)
        self.page.write_bytes(f'<link rel="canonical" href="{SITE}">'.encode())
        with self.assertRaises(ValueError):
            delivery.verify_dashboard(self.docs, self.rows)

    def test_history_matches_current_receipts_even_after_rehashing(self):
        delivery.verify_dashboard(self.docs, self.rows)
        self.history.write_bytes(self.history.read_bytes() + b"\n")
        with self.assertRaises(ValueError):
            delivery.verify_dashboard(self.docs, self.rows)
        for editions in ([self.older], [self.older, self.older, self.edition],
                         [self.older | {"number": "020"}, self.edition],
                         [self.older | {"tag": "example-v1.0.10"}, self.edition]):
            self.publish(editions)
            with self.assertRaises(ValueError):
                delivery.verify_dashboard(self.docs, self.rows)
        for key, value in (("sha256", "0" * 64), ("receipt", "receipts/other.json"),
                           ("archive", {}), ("proof_revision", None), ("verification", None),
                           ("pdf_sha256", "d" * 64), ("release_commit", "e" * 40)):
            self.publish([self.older, self.edition | {key: value}])
            with self.subTest(history=key), self.assertRaises(ValueError):
                delivery.verify_dashboard(self.docs, self.rows)

    def test_retained_earlier_receipt(self):
        old = self.older | dict(proof_revision="1" * 40, verification=delivery.PUBLIC + "/actions/runs/6")
        tag = old["tag"]
        name = f"receipts/{tag}.json"
        path = self.board / name
        links = {key: url.replace(self.record["tag"], tag) for key, url in self.record["links"].items()}
        links["verification"] = old["verification"]
        record = self.record | {key: old[key] for key in old.keys() & self.record.keys()} | dict(links=links)

        def retain(data, edition=old):
            raw = json.dumps(data).encode()
            path.write_bytes(raw)
            self.publish([dict(**edition, receipt=name, sha256=sha256(raw).hexdigest()), self.edition])

        self.publish([old, self.edition])
        delivery.verify_dashboard(self.docs, self.rows)  # No retained file yet.
        retain(record, self.older)  # The history does not independently identify this proof.
        delivery.verify_dashboard(self.docs, self.rows)
        retain(record)
        delivery.verify_dashboard(self.docs, self.rows)
        path.write_bytes(path.read_bytes() + b" ")
        with self.assertRaises(ValueError):
            delivery.verify_dashboard(self.docs, self.rows)
        for field in ("published", "proof_revision", "verification", "release", "pdf"):
            values = links if field in links else record
            current = self.rows["019"][field]
            for changed in (values | {field: current}, {k: v for k, v in values.items() if k != field}):
                retain(record | {"links": changed} if field in links else changed)
                with self.subTest(field=field, missing=field not in changed), self.assertRaises(ValueError):
                    delivery.verify_dashboard(self.docs, self.rows)
        retain(record)
        self.publish([old, self.edition])
        with self.assertRaises(ValueError):
            delivery.verify_dashboard(self.docs, self.rows)

    def test_earlier_release_metadata_without_a_proof_link(self):
        tag = self.older["tag"]
        url = f"{delivery.PUBLIC}/releases/download/{tag}/{tag}"
        pdf = dict(name=tag + ".pdf", state="uploaded", browser_download_url=url + ".pdf",
                   digest="sha256:" + "f" * 64)
        source = dict(name=tag + "-sources.zip", state="uploaded", browser_download_url=url + "-sources.zip",
                      size=31, digest="sha256:" + "0" * 64)
        release = dict(tag_name=tag, draft=False, prerelease=False, html_url=self.older["release"],
                       published_at="2026-11-24T04:06:00Z", target_commitish="main", assets=[pdf, source])
        editions = {tag: self.older}
        delivery.verify_release_assets(editions, [release])
        for change in (dict(prerelease=True), dict(target_commitish="a" * 40),
                       dict(assets=[pdf]), dict(assets=[pdf, source | {"size": 30}]),
                       dict(assets=[pdf | {"digest": "sha256:" + "1" * 64}, source])):
            with self.subTest(change=change), self.assertRaises(ValueError):
                delivery.verify_release_assets(editions, [release | change])

    def test_live_dashboard_files_are_byte_exact(self):
        deployed = {BOARD: self.page.read_bytes()}
        for name in ("filter.js", "register.css", "index.json", "history.json", self.path):
            deployed[BOARD + name] = (self.board / name).read_bytes()
        with patch.object(delivery, "fetch", side_effect=deployed.__getitem__):
            delivery.verify_dashboard(self.docs, self.rows, live=True)
            for url, original in deployed.items():
                deployed[url] = original + b"\n"
                with self.subTest(url=url), self.assertRaises(ValueError):
                    delivery.verify_dashboard(self.docs, self.rows, live=True)
                deployed[url] = original


@unittest.skipUnless((DOCS / "index.html").exists(), "requires the full public checkout")
class CatalogueDelivery(unittest.TestCase):
    def assert_dashboard_link(self, url, page):
        links = re.findall(r'<a\b[^>]*\bhref="([^"]+)"', page)
        self.assertIn(BOARD, {urljoin(url, href).partition("#")[0] for href in links})

    def test_public_editions(self):
        directory = sorted((DOCS / "papers").glob("[0-9][0-9][0-9]"))
        self.assertTrue(directory)
        rows = json.loads((DOCS / "catalogue.json").read_bytes())["papers"]
        self.assertCountEqual(rows, [paper.name for paper in directory])
        delivery.verify_dashboard(DOCS, rows)
        homepage = (DOCS / "index.html").read_text(encoding="utf-8")
        bibs = []
        urls = {SITE, SITE + "topics/", BOARD}
        self.assert_dashboard_link(SITE, homepage)
        for paper in directory:
            with self.subTest(number=paper.name):
                page = (paper / "index.html").read_text(encoding="utf-8")
                bib = (paper / "citation.bib").read_bytes()
                bibs.append(bib)
                url = SITE + "papers/" + paper.name + "/"
                urls.add(url)
                self.assert_dashboard_link(url, page)
                self.assertIn(f'href="papers/{paper.name}/"', homepage)
                meta = dict(re.findall(r'<meta name="([^"]+)" content="([^"]*)"', page))
                record = json.loads(re.search(r'<script type="application/ld\+json">(.*?)</script>', page, re.S)[1])
                self.assertEqual(record["url"], url)
                self.assertEqual(meta["citation_abstract_html_url"], url)
                self.assertEqual(meta["citation_pdf_url"], url + "paper.pdf")
                self.assertEqual(record["headline"], html.unescape(meta["citation_title"]))
                self.assertEqual(record["datePublished"], meta["citation_publication_date"].replace("/", "-"))
                self.assertIn(f'<time datetime="{record["datePublished"]}">', page)
                reference = html.unescape(re.search(r'<code id="bibtex">(.*?)</code>', page, re.S)[1])
                self.assertEqual(reference.strip(), bib.decode().strip())
                self.assertIn("url = {" + record["@id"] + "}", reference)
                self.assertIn("version = {" + record["version"] + "}", reference)
                self.assertIn("date = {" + record["datePublished"] + "}", reference)
        self.assertEqual((DOCS / "papers.bib").read_bytes(), b"\n".join(bibs))
        self.assertIn('href="papers.bib"', homepage)
        sitemap = (DOCS / "sitemap.xml").read_bytes()
        self.assertEqual(sorted(p.name for p in DOCS.glob("sitemap*.xml")), ["sitemap.xml"])
        listed = [loc.text for loc in ElementTree.fromstring(sitemap).iterfind("./{*}url/{*}loc")]
        self.assertCountEqual(listed, urls)
