"""Allocate a problem locally or update both Project Lemma research indexes."""
import argparse
import json
import os
import re
import tempfile
from pathlib import Path

ASSETS = Path(__file__).resolve().parents[1] / "assets"
NAME = re.compile(r"(\d{3,})-([a-z0-9]+(?:-[a-z0-9]+)*)")
START = "<!-- project-lemma problem index -->"
END = "<!-- end project-lemma problem index -->"
RELEASE_ROW = re.compile(
    r"^(\| \[(\d+) · .*? \| \[v\d+\.\d+\.\d+\]\(([^)]+)\))"
    r"( · \[Article\]\([^)]+\))? \|$", re.M,
)


def reader_links(number: int) -> str:
    """Stable destinations for the latest edition, even when this checkout is older."""
    url = f"https://troytsv.github.io/project-lemma/papers/{number:03d}/"
    return (f"[**Current edition**]({url}) · [PDF]({url}paper.pdf) · "
            f"[Verification]({url}#verification) · [Citation]({url}#citation)")


def write_changed(path, content):
    if path.exists() and path.read_text(encoding="utf-8") == content:
        return
    with tempfile.NamedTemporaryFile(dir=path.parent, delete=False) as f:
        f.write(content.encode("utf-8"))
    os.replace(f.name, path)


def field(value):
    if not value.strip() or any(c in value for c in "\r\n|"):
        raise ValueError("index fields must be nonempty single-line Markdown without pipes")
    return value.strip()


def edition_link(problem, status):
    """Point versioned editions to their immutable manuscript. Keep working copies local."""
    result = re.fullmatch(r"\[v(\d+\.\d+\.\d+)\]\(https://github\.com/troytsv/project-lemma/releases/tag/([a-z0-9-]+)-v\1\)", status)
    slug = "mills-14" if problem == "001-mills-number-14" else problem.split("-", 1)[1]
    if result and result[2] == slug:
        return f"https://github.com/troytsv/project-lemma/blob/{slug}-v{result[1]}/problems/{problem}/README.md"
    return problem + "/README.md"


def add_article_links(markdown, article_links):
    """Link catalogue rows to articles generated for their published releases."""
    def add_article(match):
        prefix, number, release_url, _ = match.groups()
        article = article_links.get(number)
        if article is None or release_url != article[1]:
            return match[0]
        return f"{prefix} · [Article]({article[0]}) |"

    return RELEASE_ROW.sub(add_article, markdown)


def update_index(root, problem, title, summary, status):
    path = root / "problems/README.md"
    rows = path.read_text(encoding="utf-8").splitlines()
    heading = "| Problem | Result | Status |"
    pos = rows.index(heading) + 2
    end = pos
    while end < len(rows) and rows[end].startswith("|"):
        end += 1
    path_pattern = rf"\]\((?:https://github\.com/troytsv/project-lemma/blob/[\w.-]+/problems/)?{re.escape(problem)}/README\.md\)"
    table = []
    article = ""
    for row in rows[pos:end]:
        if not re.search(path_pattern, row.split(" | ", 1)[0]):
            table.append(row)
            continue
        existing = RELEASE_ROW.fullmatch(row)
        if existing and existing[4] and existing[1].endswith(f" | {status}"):
            article = existing[4]
    number = problem.split("-", 1)[0]
    if any(f"[{number} · " in r for r in table):
        raise ValueError("identifier already belongs to another problem")
    table.append(f"| [{number} · {title}]({edition_link(problem, status)}) | {summary} | {status}{article} |")
    table.sort(key=lambda r: int(re.search(r"\[(\d+) · ", r)[1]))
    catalog = "\n".join([*rows[:pos], *table, *rows[end:]]) + "\n"
    home = root / "README.md"
    contents = home.read_text(encoding="utf-8")
    block = "\n".join([START, "", heading, "| --- | --- | --- |",
                       *[re.sub(r"\]\((?=\d+-)", "](problems/", r, count=1) for r in table], "", END])
    if START in contents or END in contents:
        if contents.count(START) != 1 or contents.count(END) != 1 or contents.index(START) > contents.index(END):
            raise ValueError("repair ambiguous root index markers first")
        before, rest = contents.split(START)
        contents = before + block + rest.split(END)[1]
    else:
        heading = "## Research index\n"
        if contents.count(heading) != 1:
            raise ValueError("expected one root Research index heading")
        contents = contents.replace(heading, heading + "\n" + block + "\n")
    write_changed(path, catalog)
    write_changed(home, contents)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--repo", type=Path, default=Path.cwd())
    commands = parser.add_subparsers(dest="command", required=True)
    new = commands.add_parser("new")
    new.add_argument("slug")
    new.add_argument("--title", required=True)
    index = commands.add_parser("index")
    index.add_argument("problem")
    index.add_argument("--title", required=True)
    index.add_argument("--summary", required=True)
    index.add_argument("--status", required=True)
    args = parser.parse_args()
    root = args.repo.resolve()
    directory = root / "problems"
    title = field(args.title)
    lock = directory / ".publication-index.lock"
    lock.mkdir()
    try:
        if args.command == "index":
            if not NAME.fullmatch(args.problem) or not (directory / args.problem / "README.md").is_file():
                raise ValueError("unknown problem directory")
            update_index(root, args.problem, title, field(args.summary), field(args.status))
            return
        if not re.fullmatch(r"[a-z0-9]+(?:-[a-z0-9]+)*", args.slug):
            raise ValueError("use a lowercase hyphenated slug")
        names = [p for p in directory.iterdir() if p.is_dir() and NAME.fullmatch(p.name)]
        existing = [p for p in names if p.name.split("-", 1)[1] == args.slug]
        if len(existing) > 1:
            raise ValueError("ambiguous problem slug")
        if existing:
            print(existing[0])
            return
        number = max((int(p.name.split("-", 1)[0]) for p in names), default=0) + 1
        dest = directory / f"{number:03d}-{args.slug}"
        with tempfile.TemporaryDirectory(dir=directory) as temp:
            draft = Path(temp) / "problem"
            (draft / "paper").mkdir(parents=True)
            (draft / "README.md").write_text(
                f"# {title}\n\n{reader_links(number)}\n", encoding="utf-8")
            citation = (ASSETS / "citation.cff").read_text(encoding="utf-8")
            (draft / "CITATION.cff").write_text(
                citation.replace("TITLE_JSON", json.dumps(title, ensure_ascii=False)), encoding="utf-8")
            for template, target in [
                ("manuscript.tex", "paper/paper.tex"),
                ("references.bib", "paper/references.bib"),
                ("publication.md", "PUBLICATION.md"),
            ]:
                data = (ASSETS / template).read_bytes()
                if template == "manuscript.tex":
                    data = data.replace(b"PAPER_NUMBER", f"{number:03d}".encode())
                (draft / target).write_bytes(data)
            draft.rename(dest)
        print(dest)
    finally:
        lock.rmdir()


if __name__ == "__main__":
    main()
