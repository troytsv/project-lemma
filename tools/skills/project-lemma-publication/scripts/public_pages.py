"""Refresh the README release links and GitHub Pages catalogue from public, versioned releases."""
import argparse
from html import escape
from html.parser import HTMLParser
import json
from pathlib import Path
import re
import subprocess
from urllib.parse import urlsplit
from xml.etree import ElementTree as ET

from audit_release import API, PROJECT, fetch
from paper_pages import RELATED_RECORDS, SITE, build_paper, paper_path, release_claim
import page_dates
from problem import add_article_links, write_changed
from reading_paths import load_paths, render_topics

PUBLIC = "https://github.com/" + PROJECT
TAG = re.compile(r"([a-z0-9-]+)-v(\d+)\.(\d+)\.(\d+)")
ROW = re.compile(r"^\| \[(\d+) · (.+?)\]\((?:https://github\.com/troytsv/project-lemma/blob/[\w.-]+/problems/)?([\w-]+)/README\.md\) \| (.+?) \| .+? \|$", re.M)
START = "<!-- project-lemma public releases -->"
END = "<!-- end project-lemma public releases -->"


def public_releases():
    page = 1
    while True:
        records = json.loads(fetch(f"{API}/releases?per_page=100&page={page}"))
        yield from records
        if len(records) < 100:
            return
        page += 1


def latest_versions(records):
    selected = {}
    for release in records:
        match = TAG.fullmatch(release["tag_name"])
        if not match or release["draft"] or release["prerelease"]:
            continue
        family, *parts = match.groups()
        version = tuple(map(int, parts))
        if family not in selected or version > selected[family][0]:
            selected[family] = (version, release)
    if not selected:
        raise ValueError("No published numbered releases found")
    return sorted((r for _, r in selected.values()), key=lambda r: r["published_at"], reverse=True)


def catalogue(repo, release):
    tag = release["tag_name"]
    family, version = tag.rsplit("-v", 1)
    # The first investigation predates the directory-based release naming scheme.
    slug = "mills-number-14" if family == "mills-14" else family
    ref = "refs/tags/" + tag
    index = subprocess.check_output(
        ["git", "-C", repo, "show", f"{ref}:problems/README.md"], encoding="utf-8"
    )
    matches = [row for row in ROW.findall(index) if row[2] == row[0] + "-" + slug]
    if len(matches) != 1:
        raise ValueError(f"Expected one numbered index entry at {tag}")
    number, title, folder, summary = matches[0]
    proof = f"problems/{folder}/formal"
    subprocess.run(["git", "-C", repo, "cat-file", "-e", f"{ref}:{proof}"], check=True)
    pdf = f"{PUBLIC}/releases/download/{tag}/{tag}.pdf"
    if not any(a["browser_download_url"] == pdf and a["state"] == "uploaded" for a in release["assets"]):
        raise ValueError(f"Published PDF missing at {tag}")
    return number, title, summary, version, pdf, f"{PUBLIC}/tree/{tag}/{proof}", f"{PUBLIC}/releases/tag/{tag}"


def blocks(entries, topics=(), *, repo=None):
    number, title, _, version, pdf, _, release = entries[0]
    markdown = (f"**Latest edition** · {number} · [{title}]({SITE}{paper_path(number)}) · "
                f"[Paper (PDF)]({pdf}) · [Version {version}]({release})")
    articles = []
    if topics:
        links = "\n".join(
            f'          <li><a href="topics/#{escape(t["slug"])}">{escape(t["title"])}</a></li>'
            for t in topics
        )
        articles.append(f"""      <div class="overview">
        <section class="selected" aria-labelledby="results">
          <h2 id="results">Selected results</h2>
          <ul role="list">
            <li>In <a href="papers/026/">Chomp on ⟨a, …, 2a − 6⟩</a>, opening at 11a − 8 wins for every odd a ≥ 39, disproving Conjecture 8.1 of García-Marco and Knauer.</li>
            <li>The <a href="papers/016/">vertex-gap number of P(n, k)</a> is determined for every generalized Petersen graph with 0 &lt; 2k &lt; n.</li>
            <li>The <a href="papers/001/">first Mills number on fourteen vertices</a> is 7/23. After deleting zero-weight edges, <a href="papers/017/">Barker’s construction is the unique optimum</a> up to relabelling.</li>
            <li>Fifteen blocks of size 27 can <a href="papers/022/">cover all pairs on at most 90 points</a>, and this bound is sharp.</li>
            <li>A (2, 3)-leaper can visit at most <a href="papers/024/">117 squares on a 6 × 20 board</a> and <a href="papers/025/">111 on an 8 × 15 board</a> without repetition. Both bounds are attained.</li>
          </ul>
        </section>
        <nav class="subjects" aria-labelledby="subjects">
          <h2 id="subjects"><a href="topics/">Browse by subject</a></h2>
          <ul role="list">
{links}
          </ul>
        </nav>
      </div>

      <div class="catalogue">
        <h2 id="preprints">All papers</h2>
        <p>{len(entries)} papers, ordered by latest release</p>
      </div>""")
    for number, title, summary, version, pdf, proof, release in entries:
        tag = release.rsplit("/", 1)[-1]
        result = escape(release_claim(tag, summary, repo) if repo else release_claim(tag, summary))
        path = paper_path(number)
        articles.append(
            f'      <article id="problem-{number}">\n'
            f'        <h3><span class="number">{number}</span> <a href="{path}">{escape(title)}</a></h3>\n'
            f'        <p>{result}</p>\n'
            f'        <ul class="links" role="list">\n'
            f'          <li><a href="{path}#verification">Verification</a></li>\n'
            f'          <li><a href="{path}paper.pdf">PDF</a></li>\n'
            f'          <li><a href="{proof}">Lean 4 source</a></li>\n'
            f'          <li><a href="{release}">Release v{version}</a></li>\n'
            f'        </ul>\n'
            f'      </article>'
        )
    return markdown, "\n\n".join(articles)


def records_index(published):
    """Index public copies and discussion separately from the current editions."""
    groups = {
        "hexagonmath.org": "Hexagon preprints",
        "palomar-registry.org": "Palomar formal proofs",
        "askully.org": "Askully discussions",
        "houseofgraphs.org": "House of Graphs data",
        urlsplit(SITE).netloc: "Graph downloads (graph6)",
    }
    rows = {host: [] for host in groups}
    seen = set()
    for number in sorted(RELATED_RECORDS):
        if number not in published:
            continue
        for entry in RELATED_RECORDS[number]:
            url = entry["url"]
            host = urlsplit(url).netloc
            if not url.startswith("https://") or url in seen or host not in groups:
                raise ValueError(f"Check related record for {number}: {url}")
            if host == urlsplit(SITE).netloc and not re.fullmatch(
                    re.escape(SITE + paper_path(number)) + r"[a-z0-9-]+\.g6", url):
                raise ValueError(f"Check graph download for {number}: {url}")
            label = f' ({entry["alternateName"]})' if entry.get("alternateName") else ""
            rows[host].append(f"[{number}]({url}){label}")
            seen.add(url)
    return "\n".join(f"- {groups[host]} · " + " · ".join(links)
                     for host, links in rows.items() if links)


def replace_block(content, block, start=START, end=END):
    if content.count(start) != 1 or content.count(end) != 1 or content.index(start) >= content.index(end):
        raise ValueError("Expected one ordered pair of listing markers")
    before, rest = content.split(start)
    return before + start + "\n" + block + "\n" + end + rest.split(end)[1]


def sitemap(entries, dates=None):
    root = ET.Element("urlset", xmlns="http://www.sitemaps.org/schemas/sitemap/0.9")
    urls = [SITE, SITE + "topics/"] + [SITE + paper_path(entry[0]) for entry in sorted(entries)]
    if len(urls) != len(set(urls)):
        raise ValueError("Two releases claim the same canonical paper URL")
    for url in urls:
        item = ET.SubElement(root, "url")
        ET.SubElement(item, "loc").text = url
        if dates and (stamp := dates.get(url.removeprefix(SITE))):
            ET.SubElement(item, "lastmod").text = stamp
    ET.indent(root)
    return ET.tostring(root, encoding="utf-8", xml_declaration=True) + b"\n"


class ProblemAnchors(HTMLParser):
    """Catch a published paper that is still listed in the hand-maintained drafts."""

    def __init__(self):
        super().__init__()
        self.seen = set()

    def handle_starttag(self, tag, attrs):
        anchor = dict(attrs).get("id") or ""
        if anchor.startswith("problem-"):
            if anchor in self.seen:
                raise ValueError(f"Duplicate {anchor}. Reconcile its published and draft entries.")
            self.seen.add(anchor)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--repo", type=Path, default=Path.cwd())
    parser.add_argument("--check", action="store_true", help="Report stale pages without writing")
    parser.add_argument("--release-inventory", type=Path, help="Use a saved public release API response")
    parser.add_argument("--changed-on", help="Reviewed date of significant changes to affected pages (YYYY-MM-DD)")
    args = parser.parse_args()
    records = json.loads(args.release_inventory.read_text(encoding="utf-8-sig")) if args.release_inventory else public_releases()
    releases = latest_versions(records)
    entries = [catalogue(args.repo, release) for release in releases]
    topics, readers = load_paths(entries, releases)
    content = blocks(entries, topics, repo=args.repo)
    docs = args.repo / "docs"
    papers = {docs / "topics/index.html": render_topics(topics)}
    for entry, release in zip(entries, releases):
        papers.update(build_paper(args.repo, entry, release, reader=readers[entry[0]]))
    papers[docs / "papers.bib"] = b"\n".join(
        papers[docs / paper_path(entry[0]) / "citation.bib"] for entry in sorted(entries)
    )
    links = {n: (SITE + paper_path(n), url) for n, _, _, _, _, _, url in entries}
    changes = {}
    for name, block in (("README.md", content[0]), ("docs/index.html", content[1]), ("problems/README.md", None)):
        path = args.repo / name
        old = path.read_text(encoding="utf-8")
        new = replace_block(old, block) if block is not None else old
        if name == "docs/index.html":
            ProblemAnchors().feed(new)
            for number in re.findall(r'href="papers/(\d{3})/"', new):
                if number not in links:
                    raise ValueError(f"Homepage links to unpublished paper {number}")
            papers[path] = new.encode()
            continue
        if name == "README.md":
            new = replace_block(new, records_index(links), "<!-- project-lemma related records -->",
                                "<!-- end project-lemma related records -->")
        new = add_article_links(new, links)
        if old != new:
            changes[path] = new
    ledger = args.repo / "tools/skills/project-lemma-publication/assets/page_dates.json"
    html = {path.relative_to(docs).as_posix().removesuffix("index.html"): data
            for path, data in papers.items() if path.name == "index.html"}
    papers[ledger], dates = page_dates.update(ledger.read_bytes() if ledger.exists() else None, html, args.changed_on)
    xml = sitemap(entries, dates)
    papers[docs / "sitemap.xml"] = papers[docs / "sitemap-papers.xml"] = xml
    stale_papers = {path: data for path, data in papers.items() if not path.is_file() or path.read_bytes() != data}
    if args.check and (changes or stale_papers):
        parser.exit(1, "Stale release listings or paper files: " + ", ".join(map(str, [*changes, *stale_papers])) + "\n")
    for path, new in changes.items():
        write_changed(path, new)
    for path, new in stale_papers.items():
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_bytes(new)
    print(f"{len(releases)} published investigations. {len(changes)} listing(s), {len(stale_papers)} paper file(s) updated.")


if __name__ == "__main__":
    main()
