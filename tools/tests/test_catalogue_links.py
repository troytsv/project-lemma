"""Offline checks of the GitHub catalogue links and release transition."""
from pathlib import Path
import re
import sys
import tempfile
import unittest

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "tools/skills/project-lemma-publication/scripts"))
from problem import add_article_links, update_index
from public_pages import PUBLIC, ROW, SITE

INDEXES = ("README.md", "problems/README.md")


class CatalogueLinksTest(unittest.TestCase):
    def test_published_rows_match_the_paper_headers(self):
        articles = {}
        for page in (ROOT / "docs/papers").glob("*/index.html"):
            text = page.read_text(encoding="utf-8")
            canonical, = re.findall(r'<link rel="canonical" href="([^"]+)">', text)
            release, = re.findall(r'href="(' + re.escape(PUBLIC) + r'/releases/tag/[^"]+)"',
                                  text.split("</header>", 1)[0])
            number = page.parent.name
            self.assertEqual(canonical, f"{SITE}papers/{number}/")
            articles[number] = (canonical, release)

        for name in INDEXES:
            with self.subTest(index=name):
                text = (ROOT / name).read_text(encoding="utf-8")
                rows = [row for row in text.splitlines() if ROW.fullmatch(row)]
                self.assertCountEqual([ROW.fullmatch(row)[1] for row in rows], articles.keys())
                for row in rows:
                    number, _, folder, _ = ROW.fullmatch(row).groups()
                    canonical, release = articles[number]
                    tag = release.rsplit("/", 1)[1]
                    version = tag.rsplit("-v", 1)[1]
                    self.assertIn(f"]({PUBLIC}/blob/{tag}/problems/{folder}/README.md)", row)
                    self.assertTrue(row.endswith(f"[v{version}]({release}) · [Article]({canonical}) |"))
                self.assertEqual(text.count(" · [Article]("), len(articles))
                self.assertEqual(add_article_links(text, articles), text)

    def test_pending_versions_and_private_rows(self):
        with tempfile.TemporaryDirectory() as tmp:
            repo = Path(tmp)
            (repo / "problems").mkdir()
            (repo / "README.md").write_text("## Research index\n", encoding="utf-8")
            (repo / "problems/README.md").write_text(
                "| Problem | Result | Status |\n| --- | --- | --- |\n", encoding="utf-8")
            problem = "026-interval-chomp-counterexample"
            canonical = f"{SITE}papers/026/"
            v103 = f"{PUBLIC}/releases/tag/interval-chomp-counterexample-v1.0.3"
            v104 = f"{PUBLIC}/releases/tag/interval-chomp-counterexample-v1.0.4"
            update_index(repo, "023-unpublished", "Private", "Pending outcome", "Draft")
            update_index(repo, problem, "Chomp", "Result", f"[v1.0.3]({v103})")
            for name in INDEXES:
                path = repo / name
                text = path.read_text(encoding="utf-8")
                linked = add_article_links(text, {"026": (canonical, v103)})
                self.assertEqual(linked.count(f"[Article]({canonical})"), 1)
                self.assertIn(" | Draft |", linked)
                path.write_text(linked, encoding="utf-8")
            update_index(repo, problem, "Chomp", "Result", f"[v1.0.3]({v103})")
            for name in INDEXES:
                self.assertIn(f"[Article]({canonical})", (repo / name).read_text(encoding="utf-8"))

            update_index(repo, problem, "Chomp", "Result", f"[v1.0.4]({v104})")
            for name in INDEXES:
                pending = (repo / name).read_text(encoding="utf-8")
                self.assertNotIn("[Article]", pending)
                self.assertEqual(add_article_links(pending, {"026": (canonical, v103)}), pending)
                published = add_article_links(pending, {"026": (canonical, v104)})
                self.assertIn(f"[v1.0.4]({v104}) · [Article]({canonical})", published)
                self.assertIn(f"/blob/interval-chomp-counterexample-v1.0.4/problems/{problem}/README.md)", published)
                self.assertEqual(add_article_links(published, {"026": (canonical, v104)}), published)

    def test_reading_paths_are_in_order(self):
        text = (ROOT / "README.md").read_text(encoding="utf-8")
        interval, = re.findall(r"^- Interval Chomp · .+$", text, re.M)
        zebra, = re.findall(r"^- Zebra paths · .+$", text, re.M)
        article = re.escape(SITE) + r"papers/(\d+)/"
        self.assertEqual(re.findall(article, interval), ["005", "026"])
        self.assertEqual(re.findall(article, zebra), ["009", "024", "025"])


if __name__ == "__main__":
    unittest.main()
