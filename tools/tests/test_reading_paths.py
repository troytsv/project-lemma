"""Offline checks for the topic index and its reviewed paper-to-release mapping."""
from copy import deepcopy
from html import escape
import json
from pathlib import Path
import re
import sys
import tempfile
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "skills/project-lemma-publication/scripts"))
from paper_pages import PUBLIC, SITE
from reading_paths import PATHS, load_paths, render_topics


class ReadingPathsTest(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        # Use the public paper headers as the independent release inventory.
        cls.entries, cls.releases = [], []
        root = Path(__file__).resolve().parents[2] / "docs/papers"
        for page in sorted(root.glob("[0-9]*/index.html")):
            header = page.read_text("utf-8").split("</header>")[0]
            tag, = re.findall(r'href="' + re.escape(PUBLIC) + r'/releases/tag/([^"]+)"', header)
            version, = re.findall(r'Version ([0-9]+\.[0-9]+\.[0-9]+)', header)
            cls.entries.append((page.parent.name, "", "", version, "", "", f"{PUBLIC}/releases/tag/{tag}"))
            cls.releases.append(dict(tag_name=tag, draft=False, prerelease=False))
        cls.data = json.loads(PATHS.read_text("utf-8"))

    def read(self, data):
        with tempfile.TemporaryDirectory() as tmp:
            path = Path(tmp) / "paths.json"
            path.write_text(data if isinstance(data, str) else json.dumps(data), encoding="utf-8")
            return load_paths(self.entries, self.releases, path)

    def test_catalogue_and_articles_match_the_released_questions(self):
        docs = Path(__file__).resolve().parents[2] / "docs"
        topics, readers = load_paths(self.entries, self.releases)
        self.assertEqual((docs / "topics/index.html").read_bytes(), render_topics(topics))
        home = (docs / "index.html").read_text("utf-8")
        sitemap = (docs / "sitemap.xml").read_text("utf-8")
        self.assertEqual((docs / "sitemap-papers.xml").read_bytes(), (docs / "sitemap.xml").read_bytes())
        self.assertIn(f"<loc>{SITE}topics/</loc>", sitemap)
        for number, row in readers.items():
            with self.subTest(number=number):
                paper = (docs / f"papers/{number}/index.html").read_text("utf-8")
                block = home.split(f'<article id="problem-{number}">')[1].split("</article>")[0]
                self.assertNotIn(escape(row["question"]), block)
                self.assertNotIn(escape(row["question"]), paper.split("</head>")[1])
                self.assertIn(f'href="../../topics/#paper-{number}"', paper)
                self.assertIn(f'href="papers/{number}/#verification"', block)
                self.assertIn(f'id="paper-{number}"', render_topics(topics).decode())
                summary = re.search(r'<meta name="description" content="([^"]+)"', paper)[1]
                self.assertIn(f"<p>{summary}</p>", block)
                self.assertIn(f'href="topics/#{row["slug"]}"', home)
                self.assertIn(f'href="../../topics/#{row["slug"]}"', paper)
                self.assertIn(f'<loc>{SITE}papers/{number}/</loc>', sitemap)
                metadata = json.loads(paper.split('<script type="application/ld+json">')[1].split('</script>')[0])
                self.assertEqual(metadata["keywords"], row["keywords"])
                self.assertEqual(metadata["url"], SITE + f"papers/{number}/")
                self.assertEqual(metadata["version"], row["tag"].rsplit("-v", 1)[1])
                self.assertLess(paper.index('id="abstract"'), paper.index('id="question"'))

    def test_graph_application_keeps_the_finite_hypothesis(self):
        topics, _ = load_paths(self.entries, self.releases)
        text = render_topics(topics).decode().split('class="edge-colouring">')[1].split("</p>")[0]
        for key in ("ν(14) = 23/7", "ν(15) = 27/8", "o(Δ)", "common centre", "344",
                    "1,160", "001/paper.pdf#page=2", "022/paper.pdf#page=2", "022/paper.pdf#page=10", "2411.04071#page=2"):
            self.assertIn(key, text)
        for number in ("001", "022"):
            changed = deepcopy(topics)
            covering = next(t for t in changed if t["slug"] == "pair-coverings")
            next(p for p in covering["papers"] if p["id"] == number)["tag"] += "-new"
            with self.subTest(number=number), self.assertRaisesRegex(ValueError, "edge-colouring"):
                render_topics(changed)

    def test_all_published_papers_once_in_reading_order(self):
        topics, papers = load_paths(self.entries, self.releases)
        self.assertEqual(topics, self.data["topics"])
        self.assertCountEqual(papers, [entry[0] for entry in self.entries])
        page = render_topics(topics)
        self.assertEqual(page, render_topics(load_paths(self.entries[::-1], self.releases[::-1])[0]))
        html = page.decode("utf-8")
        self.assertIn(f'<link rel="canonical" href="{SITE}topics/">', html)
        self.assertIn(f"{len(papers)} papers · {len(topics)} topics", html)
        self.assertIn('href="../"', html)
        self.assertEqual(re.findall(r'href="\.\./papers/(\d+)/"', html), list(papers))
        ids = re.findall(r'\bid="([^"]+)"', html)
        self.assertEqual(len(ids), len(set(ids)))
        self.assertEqual(set(re.findall(r'href="#([^"]+)"', html)) | {f"paper-{n}" for n in papers}, set(ids))
        for topic in topics:
            self.assertIn(f'id="{topic["slug"]}"', html)
            self.assertIn(escape(topic["intro"]), html)
            for row in topic["papers"]:
                number = row["id"]
                self.assertEqual(papers[number], dict(row, slug=topic["slug"], topic=topic["title"]))
                self.assertIn(f'<a href="../papers/{number}/">{escape(row["question"])}</a>', html)
                self.assertIn(escape(row["answer"]), html)

    def test_reject_missing_unknown_and_repeated_papers(self):
        data = deepcopy(self.data)
        papers = data["topics"][0]["papers"]
        row = papers.pop()
        # A single-paper topic would otherwise fail schema validation first.
        if not papers:
            with self.assertRaisesRegex(ValueError, "nonempty topic papers list"):
                self.read(data)
            first = data["topics"].pop(0)
        with self.assertRaisesRegex(ValueError, f"Missing.*{row['id']}"):
            self.read(data)
        if not papers:
            data["topics"].insert(0, first)
        papers.append(dict(row, id="999999"))
        with self.assertRaisesRegex(ValueError, "Unknown paper"):
            self.read(data)
        papers[-1] = data["topics"][1]["papers"][0]
        with self.assertRaisesRegex(ValueError, "Duplicate reading path"):
            self.read(data)

    def test_reject_stale_or_unpublished_releases(self):
        data = deepcopy(self.data)
        row = next(p for t in data["topics"] for p in t["papers"] if p["id"] == "020")
        row["tag"] = row["tag"].rsplit("-v", 1)[0] + "-v9999.0.0"
        with self.assertRaisesRegex(ValueError, "Review paper 020"):
            self.read(data)
        for flag in ("draft", "prerelease"):
            with self.subTest(flag=flag), self.assertRaisesRegex(ValueError, "Unpublished"):
                load_paths(self.entries, [dict(self.releases[0], **{flag: True}), *self.releases[1:]])
        with self.assertRaisesRegex(ValueError, "disagree"):
            load_paths(self.entries, self.releases[::-1])
        with self.assertRaisesRegex(ValueError, "Duplicate catalogue"):
            load_paths(self.entries * 2, self.releases * 2)
        with self.assertRaises(ValueError):
            load_paths(self.entries, self.releases[:-1])

    def test_reject_bad_topics_and_duplicate_json_fields(self):
        for value in (None, [], {}, {"topics": []}, {"topics": ["x"]}, '{"topics":[],"topics":[]}'):
            with self.subTest(value=value), self.assertRaises(ValueError):
                self.read(value)
        original = self.data["topics"][1]
        for field, bad in (("slug", "../papers"), ("slug", original["slug"]), ("title", original["title"]),
                           ("intro", "  "), ("papers", []), ("papers", {})):
            data = deepcopy(self.data)
            data["topics"][0][field] = bad
            with self.subTest(field=field, bad=bad), self.assertRaises(ValueError):
                self.read(data)

    def test_reject_bad_paper_fields(self):
        for field, bad in (("id", "1"), ("id", 16), ("id", "０１６"), ("tag", ""),
                           ("question", "A title"), ("answer", " "), ("keywords", None),
                           ("keywords", "graphs"), ("keywords", []), ("keywords", ["", "A"]),
                           ("keywords", [123]), ("keywords", ["Games", " games "])):
            data = deepcopy(self.data)
            data["topics"][0]["papers"][0][field] = bad
            with self.subTest(field=field, bad=bad), self.assertRaises(ValueError):
                self.read(data)
        for field in ("id", "tag", "question", "answer", "keywords"):
            data = deepcopy(self.data)
            del data["topics"][0]["papers"][0][field]
            with self.subTest(missing=field), self.assertRaisesRegex(ValueError, field):
                self.read(data)

    def test_safe_text_and_fragment_links(self):
        data = deepcopy(self.data)
        topic = data["topics"][0]
        topic.update(title="A & B", intro="Study a < b.")
        topic["papers"][0].update(question='Is "x" < y?', answer="<script>yes</script>")
        page = render_topics(self.read(data)[0]).decode()
        self.assertIn("A &amp; B", page)
        self.assertIn("Study a &lt; b.", page)
        self.assertIn("Is &quot;x&quot; &lt; y?", page)
        self.assertIn("&lt;script&gt;yes&lt;/script&gt;", page)
        self.assertNotIn("<script>", page)
