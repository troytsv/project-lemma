"""Refresh the README release links and GitHub Pages catalogue from public, versioned releases."""
import argparse
from html import escape
from html.parser import HTMLParser
import json
from pathlib import Path
import re
import subprocess
from xml.etree import ElementTree as ET

from audit_release import API, PROJECT, fetch
from paper_pages import SITE, build_paper, paper_path, release_claim
from problem import write_changed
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
    markdown = (f"**Latest paper** · {number} · {title} · "
                f"[Paper (PDF)]({pdf}) · [Version {version}]({release})")
    articles = []
    if topics:
        links = "\n".join(
            f'          <li><a href="topics/#{escape(t["slug"])}">{escape(t["title"])}</a></li>'
            for t in topics
        )
        articles.append(f"""      <nav class="subjects" aria-labelledby="subjects">
        <h2 id="subjects"><a href="topics/">Browse by subject</a></h2>
        <ul role="list">
{links}
        </ul>
      </nav>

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


def replace_block(content, block):
    if content.count(START) != 1 or content.count(END) != 1 or content.index(START) >= content.index(END):
        raise ValueError("Expected one ordered pair of public-release markers")
    before, rest = content.split(START)
    return before + START + "\n" + block + "\n" + END + rest.split(END)[1]


def sitemap(entries):
    root = ET.Element("urlset", xmlns="http://www.sitemaps.org/schemas/sitemap/0.9")
    urls = [SITE, SITE + "topics/"] + [SITE + paper_path(entry[0]) for entry in sorted(entries)]
    if len(urls) != len(set(urls)):
        raise ValueError("Two releases claim the same canonical paper URL")
    for url in urls:
        ET.SubElement(ET.SubElement(root, "url"), "loc").text = url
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
    args = parser.parse_args()
    records = json.loads(args.release_inventory.read_text(encoding="utf-8-sig")) if args.release_inventory else public_releases()
    releases = latest_versions(records)
    entries = [catalogue(args.repo, release) for release in releases]
    topics, readers = load_paths(entries, releases)
    content = blocks(entries, topics, repo=args.repo)
    xml = sitemap(entries)
    papers = {args.repo / "docs/sitemap.xml": xml,
              args.repo / "docs/sitemap-papers.xml": xml,
              args.repo / "docs/topics/index.html": render_topics(topics)}
    for entry, release in zip(entries, releases):
        papers.update(build_paper(args.repo, entry, release, reader=readers[entry[0]]))
    stale_papers = {path: data for path, data in papers.items() if not path.is_file() or path.read_bytes() != data}
    changes = {}
    for name, block in zip(("README.md", "docs/index.html"), content):
        path = args.repo / name
        old = path.read_text(encoding="utf-8")
        new = replace_block(old, block)
        if name == "docs/index.html":
            ProblemAnchors().feed(new)
        if old != new:
            changes[path] = new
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
