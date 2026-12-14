"""Offline controls for reviewed sitemap dates."""
import json
from pathlib import Path
import sys
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "skills/project-lemma-publication/scripts"))
from page_dates import update


class PageDatesTest(unittest.TestCase):
    def test_only_changed_and_new_pages_get_dates(self):
        pages = {"topics/": b"Old", "": b"Home", "papers/001/": b"Removed"}
        old, _ = update(None, pages, "2024-02-29")
        pages = {"topics/": b"New", "papers/002/": b"New paper", "": b"Home"}
        ledger, dates = update(old, pages, "2024-03-01")
        self.assertEqual(dates, {"": "2024-02-29", "papers/002/": "2024-03-01", "topics/": "2024-03-01"})
        self.assertEqual(list(json.loads(ledger)), sorted(pages))
        for day in (None, "2025-01-01"):
            self.assertEqual(update(ledger, dict(reversed(list(pages.items()))), day), (ledger, dates))

    def test_undated_changes_are_omitted_until_reviewed(self):
        old, _ = update(None, {"": b"Home", "topics/": b"Old"}, "2024-01-10")
        pages = {"": b"Home", "topics/": b"New", "papers/001/": b"New"}
        pending, dates = update(old, pages, None)
        self.assertEqual(dates, {"": "2024-01-10"})
        self.assertEqual(update(pending, pages, None), (pending, dates))
        self.assertEqual(update(pending, pages, "2024-01-12"), update(old, pages, "2024-01-12"))
        for ledger in (old, pending):
            with self.assertRaisesRegex(ValueError, "backdate"):
                update(ledger, pages, "2024-01-09")
        initial, dates = update(None, pages, None)
        self.assertEqual(dates, {})
        self.assertEqual(update(initial, pages, "2024-01-10"), update(None, pages, "2024-01-10"))

    def test_invalid_dates(self):
        for day in ("", "20240301", "2024-2-01", "2023-02-29", "9999-01-01"):
            with self.subTest(day=day), self.assertRaises(ValueError):
                update(None, {}, day)

    def test_style_changes_preserve_dates_but_content_changes_do_not(self):
        html = (b'<title>Title</title><meta name="description" content="Summary">'
                b'<link rel="canonical" href="/page/"><script type="application/ld+json">{"a":1}</script>'
                b'<body><a href="paper.pdf">Read</a></body>')
        old, dates = update(None, {"": html}, "2024-01-01")
        styled = (b'<style>body {color:red}</style><link rel="stylesheet" href="new.css"/>'
                  + html.replace(b"<body>", b'<body class="light" style="margin:0">'))
        self.assertEqual(update(old, {"": styled}, None), (old, dates))
        for token in (b"Title", b"Summary", b"/page/", b"1", b"paper.pdf", b"Read"):
            with self.subTest(token=token):
                self.assertEqual(update(old, {"": html.replace(token, b"2")}, None)[1], {})


if __name__ == "__main__":
    unittest.main()
