"""Check what a reader can recover from the proposed files before replacing the site."""
from hashlib import sha256
from html.parser import HTMLParser
import json
import re
import struct
from urllib.parse import urljoin, urlsplit
from xml.etree import ElementTree as ET

from site_metadata import AUTHOR, CARD, PERSON, SITE

# Published files maintained outside the article generator.
STATIC = {"journal.css", "verification/register.css", "papers/002/proof-map.pdf", "papers/002/proof-map.tex",
          "papers/032/nut-graph-323.g6", "favicon.ico", "favicon.png", "favicon.svg"}


def check_datasets(value, page):
    """Require explicit, reviewed attribution on every embedded Dataset."""
    if isinstance(value, list):
        for child in value:
            check_datasets(child, page)
    if not isinstance(value, dict):
        return
    types = value.get("@type", [])
    if "Dataset" in ([types] if isinstance(types, str) else types):
        creator = value.get("creator")
        if not (isinstance(creator, dict) and creator.get("@type") in ("Person", "Organization")
                and isinstance(creator.get("name"), str) and creator["name"].strip()):
            raise ValueError(f"Dataset missing named creator on {page}")
        license_url = value.get("license")
        if not isinstance(license_url, str) or not re.fullmatch(r"https://[^/\s]+/\S+", license_url):
            raise ValueError(f"Dataset missing license URL on {page}")
    for child in value.values():
        check_datasets(child, page)


class Page(HTMLParser):
    def __init__(self, url, data):
        super().__init__()
        self.url = url
        self.ids = set()
        self.links = set()
        self.icons = set()
        self.anchors = set()
        self.in_head = False
        self.in_body = False
        self.descriptions = []
        self.meta = {}
        self.authors = []
        self.in_crumbs = False
        self.crumbs = []
        self.canonical = None
        self.record = None
        self.ld = False
        self.feed(data.decode("utf-8"))
        self.close()

    def handle_starttag(self, tag, attrs):
        a = dict(attrs)
        if "id" in a:
            if a["id"] in self.ids:
                raise ValueError(f"Duplicate anchor {self.url}#{a['id']}")
            self.ids.add(a["id"])
        if tag == "head":
            self.in_head = True
        if tag == "body":
            self.in_body = True
        if tag == "nav" and "crumbs" in a.get("class", "").split():
            self.in_crumbs = True
        if tag in ("a", "link") and "href" in a:
            href = urljoin(self.url, a["href"])
            self.links.add(href)
            if tag == "a":
                self.anchors.add(href)
            elif self.in_head and a.get("rel") == "icon":
                self.icons.add(href)
            elif self.in_head and a.get("rel") == "describedby" and a.get("type") == "application/json":
                self.descriptions.append(href)
        if tag == "link" and a.get("rel") == "canonical":
            if self.canonical is not None or self.in_body:
                raise ValueError(f"Duplicate or misplaced canonical on {self.url}")
            self.canonical = a["href"]
        if tag == "meta" and self.in_head and (key := a.get("name") or a.get("property")):
            if key == "citation_author":
                self.authors.append(a["content"])
            elif key in self.meta:
                raise ValueError(f"Duplicate metadata {key} on {self.url}")
            self.meta[key] = a["content"]
        if tag == "script":
            self.ld = a.get("type") == "application/ld+json"

    def handle_data(self, text):
        if self.in_crumbs:
            self.crumbs.append(text)
        if self.ld:
            self.record = json.loads(text)
            check_datasets(self.record, self.url)

    def handle_endtag(self, tag):
        if tag == "nav":
            self.in_crumbs = False
        if tag == "head":
            self.in_head = False
        if tag == "script":
            self.ld = False


def check_preview(page, article):
    meta = page.meta
    expected = {
        "og:type": "article" if article else "website", "og:url": page.url,
        "og:image": CARD, "og:image:width": "1280", "og:image:height": "640",
        "twitter:image": CARD, "twitter:card": "summary_large_image",
        "twitter:image:alt": meta.get("og:image:alt"), "twitter:title": meta.get("og:title"),
        "og:description": meta.get("description"), "twitter:description": meta.get("description"),
    }
    if (not meta.get("og:title") or not meta.get("description") or not meta.get("og:image:alt")
            or any(meta.get(key) != value for key, value in expected.items())
            or not {SITE + "favicon." + ext for ext in ("ico", "png", "svg")} <= page.icons):
        raise ValueError(f"Missing or inconsistent link preview on {page.url}")
    if article:
        if not re.match(r"Project Lemma\s+\S", "".join(page.crumbs).strip()):
            raise ValueError(f"Missing or joined navigation text on {page.url}")
    elif any(key.startswith("citation_") for key in meta):
        raise ValueError(f"Unexpected citation tags on {page.url}")


def verify_site(docs, pending=None, *, readme=None):
    """Check the whole proposed generation or the already installed site."""
    building = pending is not None
    pending = pending or {}

    def read(name):
        path = docs / name
        if building and path not in pending:
            raise ValueError(f"Missing generated file: {name}")
        data = pending[path] if building else path.read_bytes()
        if name.endswith((".html", ".bib", ".json", ".txt")) and re.search(
                rb"(?i)file:///|[a-z]:[/\\]Users[/\\]|(?:^|[\"' (])(?:\.\./)*tmp/|/\.codex/", data):
            raise ValueError(f"Private path in {name}")
        return data

    catalogue = json.loads(read("catalogue.json"))
    rows = catalogue["papers"]
    if catalogue.get("schema") != 1 or not rows or any(not re.fullmatch("[0-9]{3}", n) for n in rows):
        raise ValueError("Invalid edition catalogue")
    paths = ["", "topics/", "verification/"] + ["papers/" + n + "/" for n in rows]
    pages = {SITE + path: Page(SITE + path, read(path + "index.html")) for path in paths}
    home = pages[SITE]
    graph = (home.record or {}).get("@graph", [])
    if (PERSON not in graph or not set(PERSON["sameAs"]) <= home.anchors
            or {node.get("@type") for node in graph if node.get("author") == {"@id": PERSON["@id"]}}
            != {"WebSite", "CollectionPage"}):
        raise ValueError("Check author identity on the homepage")
    xml = ET.fromstring(read("sitemap.xml"))
    locations = [loc.text for loc in xml.findall("{*}url/{*}loc")]
    if locations != list(pages) or read("sitemap.txt").decode().splitlines() != locations:
        raise ValueError("The XML and text sitemaps must list the same canonical pages")
    image = (docs / CARD.removeprefix(SITE)).read_bytes()
    if (image[:8] != b"\x89PNG\r\n\x1a\n" or image[16:24] != struct.pack(">II", 1280, 640)
            or len(image) >= 1_000_000):
        raise ValueError("Expected a 1280 by 640 PNG preview under 1 MB")
    verification = SITE + "verification/"
    if catalogue.get("verification_index") != verification + "index.json":
        raise ValueError("Wrong verification index in the catalogue")
    if verification not in pages[SITE].links or not (docs / "verification/filter.js").is_file():
        raise ValueError("Missing verification navigation or filters")
    for n, row in rows.items():
        receipt = "verification/receipts/" + row["tag"] + ".json"
        article = pages[row["article"]]
        if (verification + "#paper-" + n not in article.anchors
                or SITE + receipt not in pages[verification].anchors
                or SITE + receipt not in article.anchors
                or article.descriptions != [SITE + receipt]):
            raise ValueError(f"Missing verification links for {n}")
        read(receipt)
    read("verification/index.json")
    read("verification/history.json")
    existing = {p.parent.name for p in docs.glob("papers/[0-9][0-9][0-9]/index.html")}
    if extra := existing - rows.keys():
        raise ValueError(f"Unlisted article routes, reconcile before publishing: {sorted(extra)}")

    def check_link(url, link):
        if not link.startswith(SITE):
            target = urlsplit(link)
            if target.scheme != "https" or target.netloc == urlsplit(SITE).netloc:
                raise ValueError(f"Unexpected destination on {url}: {link}")
            return
        base, _, fragment = link.partition("#")
        base = base.removesuffix("index.html")
        path = base.removeprefix(SITE)
        if base in pages:
            if fragment and fragment not in pages[base].ids:
                raise ValueError(f"Missing anchor from {url}: {link}")
        elif path.endswith("/") or not (docs / path).is_file() and (docs / path) not in pending:
            raise ValueError(f"Missing local destination from {url}: {link}")
        elif building and path not in STATIC and docs / path not in pending:
            raise ValueError(f"Missing generated file: {path}")

    for url, page in pages.items():
        if page.canonical != url:
            raise ValueError(f"Wrong canonical URL for {url}")
        check_preview(page, url.startswith(SITE + "papers/"))
        for link in page.links:
            check_link(url, link)
    if readme is None:
        readme = (docs.parent / "README.md").read_text(encoding="utf-8")
    for link in re.findall(r"\]\((" + re.escape(SITE) + r"[^\s)]+)\)", readme):
        check_link("README.md", link)

    for n, row in rows.items():
        path = f"papers/{n}/"
        url = SITE + path
        page = pages[url]
        record = page.record or {}
        pdf = sha256(read(path + "paper.pdf")).hexdigest()
        metadata = {"title": "citation_title", "article": "citation_abstract_html_url"}
        if (url != row["article"] or url not in pages[SITE].links or url not in pages[SITE + "topics/"].links
                or not {"abstract", "question", "verification", "citation", "bibtex"} <= page.ids
                or page.meta.get("citation_technical_report_number") != n
                or not page.authors or page.authors != [person["name"] for person in record.get("author", [])]
                or (AUTHOR in page.authors and PERSON not in record["author"])
                or record.get("@type") != "ScholarlyArticle"
                or page.meta.get("citation_publication_date") != record.get("datePublished", "").replace("-", "/")
                or page.meta.get("og:title") != row["title"]
                or record.get("encoding", {}).get("contentUrl") != url + "paper.pdf"
                or page.meta.get("citation_pdf_url") != url + "paper.pdf"
                or page.meta.get("citation_online_date") != row["published"].replace("-", "/")
                or any(row[key] != page.meta.get(name) for key, name in metadata.items())
                or (record.get("@id"), record.get("version"), record.get("headline")) !=
                   (row["release"], row["version"], row["title"])
                or pdf != row["pdf_sha256"] or pdf != record.get("encoding", {}).get("sha256")
                or any(row[key] not in page.links for key in
                       ("release", "tex", "bibtex", "statement", "proof", "verification"))):
            raise ValueError(f"Article or edition mismatch for {n}")
        bib = read(path + "citation.bib").decode()
        if not all(f"{key} = {{{value}}}" in bib for key, value in
                   (("number", n), ("version", row["version"]), ("url", row["release"]))):
            raise ValueError(f"Wrong citation for {n}")
        read(path + "source.txt")
    if read("papers.bib") != b"\n".join(read(f"papers/{n}/citation.bib") for n in sorted(rows)):
        raise ValueError("Combined bibliography differs from the articles")
    return rows
