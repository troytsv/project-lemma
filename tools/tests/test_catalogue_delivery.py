"""Read the rendered edition data independently of the site builder."""
import html
import json
from pathlib import Path
import re
import unittest
from xml.etree import ElementTree


ROOT = Path(__file__).resolve().parents[2]
DOCS = ROOT / "docs"
SITE = "https://troytsv.github.io/project-lemma/"


@unittest.skipUnless((DOCS / "index.html").exists(), "requires the full public checkout")
class CatalogueDelivery(unittest.TestCase):
    def test_public_editions(self):
        directory = sorted((DOCS / "papers").glob("[0-9][0-9][0-9]"))
        self.assertTrue(directory)
        homepage = (DOCS / "index.html").read_text(encoding="utf-8")
        bibs = []
        urls = {SITE, SITE + "topics/"}
        for paper in directory:
            with self.subTest(number=paper.name):
                page = (paper / "index.html").read_text(encoding="utf-8")
                bib = (paper / "citation.bib").read_bytes()
                bibs.append(bib)
                url = SITE + "papers/" + paper.name + "/"
                urls.add(url)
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
