"""Refresh the README release links and GitHub Pages catalogue from public, versioned releases."""
import argparse
from html import escape
from html.parser import HTMLParser
import json
from pathlib import Path
import re
import subprocess

from audit_release import API, PROJECT, fetch
from problem import write_changed

PUBLIC = "https://github.com/" + PROJECT
TAG = re.compile(r"([a-z0-9-]+)-v(\d+)\.(\d+)\.(\d+)")
ROW = re.compile(r"^\| \[(\d+) · (.+?)\]\(([\w-]+)/README\.md\) \| (.+?) \| .+? \|$", re.M)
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


def blocks(entries):
    number, title, _, version, pdf, _, release = entries[0]
    markdown = (f"**Latest preprint** · {number} · {title} · "
                f"[Paper (PDF)]({pdf}) · [Version {version}]({release})")
    articles = []
    for number, title, summary, version, pdf, proof, release in entries:
        result = re.sub(r"\$([^$]+)\$", r"<code>\1</code>", escape(summary))
        articles.append(
            f'      <article id="problem-{number}">\n'
            f'        <h3><span class="number">{number}</span> {escape(title)}</h3>\n'
            f'        <p>{result}</p>\n'
            f'        <ul class="links" role="list">\n'
            f'          <li><a href="{pdf}">Paper (PDF)</a></li>\n'
            f'          <li><a href="{proof}">Lean proof</a></li>\n'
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
    args = parser.parse_args()
    releases = latest_versions(public_releases())
    content = blocks([catalogue(args.repo, r) for r in releases])
    changes = {}
    for name, block in zip(("README.md", "docs/index.html"), content):
        path = args.repo / name
        old = path.read_text(encoding="utf-8")
        new = replace_block(old, block)
        if name == "docs/index.html":
            ProblemAnchors().feed(new)
        if old != new:
            changes[path] = new
    if args.check and changes:
        parser.exit(1, "Stale release listings: " + ", ".join(map(str, changes)) + "\n")
    for path, new in changes.items():
        write_changed(path, new)
    print(f"{len(releases)} published investigations. {len(changes)} page(s) updated.")


if __name__ == "__main__":
    main()
