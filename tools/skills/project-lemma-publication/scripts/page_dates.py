"""Track reviewed sitemap dates independently of release and build dates."""
from datetime import date, datetime, timezone
from hashlib import sha256
from html.parser import HTMLParser
import json
import re


class _Content(HTMLParser):
    def __init__(self):
        super().__init__()
        self.parts = []
        self.in_style = False

    def handle_starttag(self, tag, attrs):
        if tag == "style":
            self.in_style = True
            return
        if tag == "link" and "stylesheet" in (dict(attrs).get("rel") or "").lower().split():
            return
        self.parts.append((tag, sorted((k, v) for k, v in attrs if k not in {"class", "style"})))

    def handle_endtag(self, tag):
        if tag == "style":
            self.in_style = False
        elif tag != "link":
            self.parts.append("/" + tag)

    def handle_data(self, data):
        if not self.in_style and data.strip():
            self.parts.append(("text", " ".join(data.split())))


def _digest(html):
    content = _Content()
    content.feed(html.decode("utf-8"))
    content.close()
    return sha256(json.dumps(content.parts, separators=(",", ":")).encode()).hexdigest()


def _validate(value):
    if (not isinstance(value, str) or not re.fullmatch(r"[0-9]{4}-[0-9]{2}-[0-9]{2}", value)
            or date.fromisoformat(value) > datetime.now(timezone.utc).date()):
        raise ValueError(f"Expected YYYY-MM-DD no later than today (UTC), got {value!r}")


def update(old_bytes, pages, changed_on):
    """Return ledger bytes and only the dates known for these exact page contents."""
    if changed_on is not None:
        _validate(changed_on)
    old = json.loads(old_bytes) if old_bytes is not None else {}
    ledger = {}
    dates = {}
    for path, html in sorted(pages.items()):
        prior = old.get(path, {})
        previous = prior.get("lastmod", prior.get("previous_lastmod"))
        if previous is not None:
            _validate(previous)
        digest = _digest(html)
        entry = {"sha256": digest}
        stamp = prior.get("lastmod") if digest == prior.get("sha256") else None
        if stamp is None:
            stamp = changed_on
        if stamp is not None:
            if previous and stamp < previous:
                raise ValueError(f"Cannot backdate {path or '/'} from {previous} to {stamp}")
            dates[path] = entry["lastmod"] = stamp
        elif previous:
            entry["previous_lastmod"] = previous
        ledger[path] = entry
    return (json.dumps(ledger, sort_keys=True, indent=2) + "\n").encode(), dates
