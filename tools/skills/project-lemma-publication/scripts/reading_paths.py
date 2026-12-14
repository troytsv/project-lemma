"""Build the public topic index from reader questions tied to exact releases."""
from html import escape
import json
from pathlib import Path
import re

from paper_pages import SITE, STYLE, paper_path

PATHS = Path(__file__).resolve().parents[1] / "assets/reading_paths.json"


def _unique_fields(pairs):
    fields = dict(pairs)
    if len(fields) != len(pairs):
        raise ValueError("Duplicate JSON field in reading paths")
    return fields


def _text(value):
    return isinstance(value, str) and value.strip() and value.isprintable()


def _record(record, fields, collection, label):
    if not isinstance(record, dict) or set(record) != {*fields, collection}:
        raise ValueError(f"Expected {label} fields {', '.join((*fields, collection))}")
    for field in fields:
        if not _text(record[field]):
            raise ValueError(f"Missing or invalid {label} {field}")
    if not isinstance(record[collection], list) or not record[collection]:
        raise ValueError(f"Expected a nonempty {label} {collection} list")


def load_paths(entries, releases, path=None):
    """Match each published catalogue entry to one question in editorial reading order."""
    tags = {}
    for entry, release in zip(entries, releases, strict=True):
        number, tag = entry[0], release["tag_name"]
        if number in tags or tag in tags.values():
            raise ValueError(f"Duplicate catalogue number or tag for {number} at {tag}")
        if release.get("draft") or release.get("prerelease"):
            raise ValueError(f"Unpublished release for {number} at {tag}")
        if not entry[-1].endswith("/releases/tag/" + tag) or not tag.endswith("-v" + entry[3]):
            raise ValueError(f"Catalogue and release disagree for {number} at {tag}")
        tags[number] = tag

    data = json.loads(Path(path or PATHS).read_text(encoding="utf-8-sig"), object_pairs_hook=_unique_fields)
    _record(data, (), "topics", "reading paths")
    slugs, titles, by_number = set(), set(), {}
    for topic in data["topics"]:
        _record(topic, ("slug", "title", "intro"), "papers", "topic")
        slug, title = topic["slug"], topic["title"]
        if not re.fullmatch(r"[a-z][a-z0-9]*(?:-[a-z0-9]+)*", slug):
            raise ValueError(f"Invalid topic slug {slug!r}")
        if slug in slugs or title.strip().casefold() in titles:
            raise ValueError(f"Duplicate topic slug or title at {slug}")
        slugs.add(slug)
        titles.add(title.strip().casefold())
        for paper in topic["papers"]:
            _record(paper, ("id", "tag", "question", "answer"), "keywords", f"paper in {slug}")
            number = paper["id"]
            paper_path(number)
            if number in by_number:
                raise ValueError(f"Duplicate reading path for paper {number}")
            if number not in tags:
                raise ValueError(f"Unknown paper {number} in reading paths")
            if paper["tag"] != tags[number]:
                raise ValueError(f"Review paper {number} for {tags[number]} before updating its reading path")
            if not paper["question"].strip().endswith("?"):
                raise ValueError(f"Expected a question for paper {number}")
            keywords = paper["keywords"]
            if not all(map(_text, keywords)) or len({key.strip().casefold() for key in keywords}) != len(keywords):
                raise ValueError(f"Invalid or duplicate keywords for paper {number}")
            by_number[number] = dict(paper, slug=slug, topic=title)
    missing = tags.keys() - by_number.keys()
    if missing:
        raise ValueError("Missing reading paths for papers " + ", ".join(sorted(missing)))
    return data["topics"], by_number


TOPIC_STYLE = """
.paths { overflow-wrap: anywhere; }
.paths header { margin: 1.7rem 0 1.2rem; }
.paths h1 { letter-spacing: -.03em; }
.paths h2 { font-size: clamp(1.65rem, 4vw, 2.1rem); scroll-margin-top: 1.5rem; }
.paths h3 { font: 400 1.35rem/1.32 Georgia, serif; margin: 0 0 .5rem; }
.paths h3 a { text-decoration-thickness: 1px; }
.paths a:hover { text-decoration-thickness: 2px; }
.paths .index { display: grid; gap: 0 1.75rem; grid-template-columns: repeat(2, minmax(0, 1fr));
  padding: 0; margin: 0; list-style: none; }
.paths .index li { border-top: 1px solid #c9d0c8; }
.paths .index a { display: flex; align-items: baseline; justify-content: space-between;
  gap: .75rem; padding: .65rem 0; line-height: 1.35; text-decoration: none; }
.paths .index a:hover span:first-child { text-decoration: underline; }
.paths .index .details { font-size: .85rem; white-space: nowrap; }
.paths section { margin-top: 2rem; border-color: #809c8e; padding-top: 1.7rem; }
.paths article { display: grid; grid-template-columns: 5.25rem minmax(0, 1fr);
  margin-top: 1.3rem; }
.paths article .details { font-size: .8rem; font-weight: 650; padding-top: .3rem; }
.paths article p { margin-bottom: 0; }
.paths .return { display: inline-block; margin-top: 1.2rem; font-size: .9rem; }
@media (max-width: 45rem) {
  .paths .index, .paths article { display: block; }
  .paths article .details { display: block; padding: 0 0 .2rem; }
}"""


def _count(n, noun):
    return f"{n} {noun}" + ("" if n == 1 else "s")


def _article(paper):
    number = paper["id"]
    return f"""      <article id="paper-{number}">
        <span class="details">Paper {number}</span>
        <div>
          <h3><a href="../{paper_path(number)}">{escape(paper["question"])}</a></h3>
          <p>{escape(paper["answer"])}</p>
        </div>
      </article>"""


def colouring_link(topic):
    """The page reference and finite example are specific to these reviewed editions."""
    if topic["slug"] != "pair-coverings":
        return ""
    tags = {p["id"]: p["tag"] for p in topic["papers"]}
    if (tags.get("001"), tags.get("022")) != ("mills-14-v1.0.3", "fifteen-block-coverings-v1.0.3"):
        raise ValueError("Check the edge-colouring constants and section link against the new editions")
    return """
      <p class="edge-colouring">For simultaneous edge colouring of graphs of maximum degree Δ,
      <a href="https://arxiv.org/pdf/2411.04071#page=2">Boyadzhiyska, Lang, Lo and Molloy, Theorem 1.1</a>
      gives the worst-case simultaneous chromatic index ν(k)Δ + o(Δ) for a fixed number k of graphs as Δ grows.
      The fractional matching constants are <a href="../papers/001/paper.pdf#page=2">ν(14) = 23/7</a> and
      <a href="../papers/022/paper.pdf#page=2">ν(15) = 27/8</a>. For fifteen stars with a common centre and
      maximum degree at most 344, the worst case is exactly
      <a href="../papers/022/paper.pdf#page=10">1,160 colours (Paper 022, §7)</a>.</p>"""


def render_topics(topics):
    links, sections = [], []
    total = sum(len(topic["papers"]) for topic in topics)
    for topic in topics:
        slug, title = escape(topic["slug"]), escape(topic["title"])
        count = _count(len(topic["papers"]), "paper")
        links.append(f'        <li><a href="#{slug}"><span>{title}</span> '
                     f'<span class="details">{count}</span></a></li>')
        articles = "\n".join(map(_article, topic["papers"]))
        sections.append(f"""    <section aria-labelledby="{slug}">
      <h2 id="{slug}">{title}</h2>
      <p>{escape(topic["intro"])}</p>{colouring_link(topic)}
{articles}
      <a class="return" href="#topic_index">Back to topics</a>
    </section>""")
    navigation = "\n".join(links)
    body = "\n\n".join(sections)
    return f"""<!doctype html>
<html lang="en">
<head>
  <meta charset="utf-8">
  <meta name="viewport" content="width=device-width, initial-scale=1">
  <title>Papers by topic | Project Lemma</title>
  <meta name="description" content="Explore Project Lemma’s preprints on graph labelling, pair coverings, reflections and games through short questions and answers, with links to the Lean proofs.">
  <link rel="canonical" href="{SITE}topics/">
  <meta name="twitter:card" content="summary">
  <style>
{STYLE}
{TOPIC_STYLE}
  </style>
</head>
<body>
  <main class="paths">
    <nav aria-label="Project navigation"><a href="../">Project Lemma</a> · <a href="../#preprints">All papers</a></nav>
    <header>
      <h1>Papers by topic</h1>
      <p class="details">{_count(total, "paper")} · {_count(len(topics), "topic")}</p>
    </header>
    <nav id="topic_index" aria-label="Topics">
      <ol class="index" role="list">
{navigation}
      </ol>
    </nav>

{body}
    <footer><a href="https://github.com/troytsv/project-lemma/blob/main/AI_DISCLOSURE.md">AI contributions and review</a></footer>
  </main>
</body>
</html>
""".encode("utf-8")
