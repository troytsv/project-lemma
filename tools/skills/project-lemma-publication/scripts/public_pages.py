"""Refresh the README release links and GitHub Pages catalogue from public, versioned releases."""
import argparse
from html import escape
from html.parser import HTMLParser
import json
import os
from pathlib import Path
from tempfile import TemporaryDirectory
import re
import subprocess
from urllib.parse import urlsplit
from xml.etree import ElementTree as ET

from audit_release import PROJECT
from catalogue_check import verify_site
from verification_dashboard import generate as verification_pages
from catalogue_inputs import Inputs, check_release_history, public_releases
from paper_pages import RELATED_RECORDS, SITE, build_paper, paper_path, release_claim
import page_dates
from problem import add_article_links
from reading_paths import load_paths, render_topics
from site_metadata import home_metadata

PUBLIC = "https://github.com/" + PROJECT
TAG = re.compile(r"([a-z0-9-]+)-v(\d+)\.(\d+)\.(\d+)")
ROW = re.compile(r"^\| \[(\d+) · (.+?)\]\((?:https://github\.com/troytsv/project-lemma/blob/[\w.-]+/problems/)?([\w-]+)/README\.md\) \| (.+?) \| .+? \|$", re.M)
START = "<!-- project-lemma public releases -->"
END = "<!-- end project-lemma public releases -->"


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
                f"[Paper (PDF)]({pdf}) · [Version {version}]({release}) · "
                f"[Verification by paper]({SITE}verification/)")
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
            <li>A zebra jumps two squares along one axis and three along the other. Without revisiting a square it can reach <a href="papers/024/">117 of 120 squares on a 6 × 20 board</a> or <a href="papers/025/">111 of 120 on an 8 × 15 board</a>. Both are best possible.</li>
            <li>In <a href="papers/026/">Chomp on ⟨a, …, 2a − 6⟩</a>, opening at <span class="term">11a − 8</span> wins for every odd <span class="term">a ≥ 39</span>, disproving Conjecture 8.1 of García-Marco and Knauer.</li>
            <li>The <a href="papers/016/">vertex-gap number of P(n, k)</a> is determined for every generalized Petersen graph with 0 &lt; 2k &lt; n.</li>
            <li>The <a href="papers/001/">first Mills number on fourteen vertices</a> is 7/23. After deleting zero-weight edges, <a href="papers/017/">Barker’s construction is the unique optimum</a> up to relabelling.</li>
            <li>With fifteen blocks of size at most 27, the largest pair covering has <a href="papers/022/">90 points</a>. At capacity 26 the maximum <a href="papers/031/">drops to 86</a>, one below the formula.</li>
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
        <ul class="links" role="list">
          <li><a href="verification/">Verification by paper</a></li>
          <li><a href="papers.bib" download>All citations (BibTeX)</a></li>
          <li><a href="catalogue.json">Editions and proofs (JSON)</a></li>
        </ul>
      </div>""")
    descriptions = {p["id"]: p["description"] for t in topics for p in t["papers"] if "description" in p}
    for number, title, summary, version, pdf, proof, release in entries:
        tag = release.rsplit("/", 1)[-1]
        claim = release_claim(tag, summary, repo) if repo else release_claim(tag, summary)
        result = escape(descriptions.get(number, claim))
        path = paper_path(number)
        articles.append(
            f'      <article id="problem-{number}">\n'
            f'        <h3><span class="number">{number}</span> <a href="{path}">{escape(title)}</a></h3>\n'
            f'        <p>{result}</p>\n'
            f'        <ul class="links" role="list">\n'
            f'          <li><a href="{path}#verification">Verification</a></li>\n'
            f'          <li><a href="{path}paper.pdf">PDF</a></li>\n'
            f'          <li><a href="{path}#citation">Cite</a></li>\n'
            f'          <li><a href="{proof}">Lean 4 source</a></li>\n'
            f'          <li><a href="{release}">Release v{version}</a></li>\n'
            f'        </ul>\n'
            f'      </article>'
        )
    return markdown, "\n\n".join(articles)


def records_index(published):
    """Index public copies and discussion separately from the current editions."""
    groups = {
        "hexagonmath.org": "Hexagon · preprints",
        "palomar-registry.org": "Palomar · registered proofs",
        "askully.org": "Askully · discussions",
        "houseofgraphs.org": "House of Graphs · examples",
        urlsplit(SITE).netloc: "Graph files · graph6",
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
    lines = ["| Source | Paper numbers |", "| --- | --- |"]
    for host, links in rows.items():
        if links:
            lines.append(f"| {groups[host]} | " + " · ".join(links) + " |")
    return "\n".join(lines) if seen else ""



def replace_block(content, block, start=START, end=END):
    if content.count(start) != 1 or content.count(end) != 1 or content.index(start) >= content.index(end):
        raise ValueError("Expected one ordered pair of listing markers")
    before, rest = content.split(start)
    return before + start + "\n" + block + "\n" + end + rest.split(end)[1]


def sitemap_urls(entries):
    urls = [SITE, SITE + "topics/", SITE + "verification/"] + [SITE + paper_path(entry[0]) for entry in sorted(entries)]
    if len(urls) != len(set(urls)):
        raise ValueError("Two releases claim the same canonical paper URL")
    return urls


def sitemap(entries, dates=None):
    root = ET.Element("urlset", xmlns="http://www.sitemaps.org/schemas/sitemap/0.9")
    for url in sitemap_urls(entries):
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


def install(repo, outputs):
    """Stage the complete change and its rollback on the same volume."""
    if not outputs:
        return
    root = repo.resolve()
    for path in outputs:
        if not path.resolve().is_relative_to(root) or path.is_symlink() or (path.exists() and not path.is_file()):
            raise ValueError(f"Unexpected output destination: {path}")

    with TemporaryDirectory(prefix=".catalogue-", dir=repo) as scratch:
        prepared = {}
        for i, (path, data) in enumerate(outputs.items()):
            staged = Path(scratch) / str(i)
            staged.write_bytes(data)
            backup = None
            if path.exists():
                backup = Path(scratch) / "before" / path.relative_to(repo)
                backup.parent.mkdir(parents=True, exist_ok=True)
                backup.write_bytes(path.read_bytes())
            prepared[path] = staged, backup
        created = []
        try:
            for path, (staged, backup) in prepared.items():
                parent = path.parent
                missing = []
                while not parent.exists():
                    missing.append(parent)
                    parent = parent.parent
                for directory in reversed(missing):
                    directory.mkdir()
                    created.append(directory)
                if path.exists() != bool(backup) or (backup and path.read_bytes() != backup.read_bytes()):
                    raise ValueError(f"Concurrent edit at {path}")
                os.replace(staged, path)
        except BaseException as error:
            blocked = []
            for path, (staged, backup) in reversed(prepared.items()):
                if staged.exists():
                    continue
                try:
                    if path.read_bytes() != outputs[path]:
                        blocked.append(path)
                    elif backup:
                        os.replace(backup, path)
                    else:
                        path.unlink()
                except OSError:
                    blocked.append(path)
            for directory in reversed(created):
                try:
                    directory.rmdir()  # only empty directories created by this call
                except OSError:
                    pass
            if blocked:
                recovery = Path(scratch + "-recovery")
                Path(scratch).rename(recovery)
                raise RuntimeError(f"Rollback incomplete for {blocked}. Saved originals in {recovery}") from error
            raise


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--repo", type=Path, default=Path.cwd())
    parser.add_argument("--check", action="store_true", help="Report stale pages without writing")
    parser.add_argument("--release-inventory", type=Path, help="Use a saved public release API response")
    parser.add_argument("--save-inputs", type=Path, help="Save GitHub inputs outside the checkout for replay")
    parser.add_argument("--offline-inputs", type=Path, help="Use only a pinned capture and local tags")
    parser.add_argument("--input-sha256", help="Independently retained SHA-256 of --offline-inputs")
    parser.add_argument("--changed-on", help="Reviewed date of significant changes to affected pages (YYYY-MM-DD)")
    args = parser.parse_args()
    if bool(args.offline_inputs) != bool(args.input_sha256):
        parser.error("--offline-inputs and --input-sha256 must be supplied together")
    if args.offline_inputs:
        if args.release_inventory or args.save_inputs:
            parser.error("Offline replay cannot be mixed with other input sources")
        os.environ["GIT_NO_LAZY_FETCH"] = "1"
        inputs = Inputs.read(args.offline_inputs, args.input_sha256)
    else:
        if args.save_inputs and args.save_inputs.resolve().is_relative_to(args.repo.resolve()):
            parser.error("Keep the input capture outside the public checkout")
        records = (json.loads(args.release_inventory.read_text(encoding="utf-8-sig"))
                   if args.release_inventory else list(public_releases()))
        inputs = Inputs(records)
    check_release_history(args.repo, inputs.releases, TAG)
    releases = latest_versions(inputs.releases)
    entries = [catalogue(args.repo, release) for release in releases]
    topics, readers = load_paths(entries, releases)
    docs = args.repo / "docs"
    papers = {docs / "topics/index.html": render_topics(topics)}
    catalogue_rows = {}
    for entry, release in zip(entries, releases, strict=True):
        papers.update(build_paper(args.repo, entry, release, reader=readers[entry[0]],
                                  inputs=inputs, catalogue_rows=catalogue_rows))
    cards = [(n, catalogue_rows[n]["title"], *rest) for n, _, *rest in entries]
    content = blocks(cards, topics, repo=args.repo)
    papers.update(verification_pages(args.repo, catalogue_rows, releases, inputs))
    papers[docs / "catalogue.json"] = (json.dumps(
        {"schema": 1, "verification_index": SITE + "verification/index.json",
         "papers": dict(sorted(catalogue_rows.items()))},
        ensure_ascii=False, indent=2) + "\n").encode()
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
            new = replace_block(new, home_metadata(), "<!-- project-lemma metadata -->",
                                "<!-- end project-lemma metadata -->")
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
    papers[docs / "sitemap.xml"] = xml
    papers[docs / "sitemap.txt"] = ("\n".join(sitemap_urls(entries)) + "\n").encode()
    verify_site(docs, papers, readme=changes.get(args.repo / "README.md"))
    stale_papers = {path: data for path, data in papers.items() if not path.is_file() or path.read_bytes() != data}
    if args.check and (changes or stale_papers):
        parser.exit(1, "Stale release listings or paper files: " + ", ".join(map(str, [*changes, *stale_papers])) + "\n")
    if args.save_inputs:
        print("Catalogue input SHA-256:", inputs.save(args.save_inputs))
    install(args.repo, {**{path: value.encode() for path, value in changes.items()}, **stale_papers})
    print(f"{len(releases)} published investigations. {len(changes)} listing(s), {len(stale_papers)} paper file(s) updated.")


if __name__ == "__main__":
    main()
