"""Screen the exact publication PDF. A clean result still requires visual review."""
import argparse
import hashlib
import io
import re
import unicodedata
from pathlib import Path


VERSION = re.compile(r"\b(?:version|preprint)\s+v?(\d+\.\d+\.\d+)(?![\w.-]*\w)", re.I)
MARKER = re.compile(
    r"\b(?:private (?:editorial )?draft|editorial draft|private preview|internal (?:use|review|only)"
    r"|do not (?:publish|distribute|circulate)|not for (?:publication|distribution|circulation)"
    r"|draftfield|draft|todo|fixme|tbd|for review only|work in progress"
    r"|unreleased candidate|release candidate|confidential)\b"
    r"|^\s*(?:private|draft|preview|proof copy)\s*$", re.I | re.M)


def text(s):
    return " ".join(unicodedata.normalize("NFKC", s).split())


def inspect(pages, metadata, version):
    issues = []
    if not pages:
        return ["no pages"]
    # A citation later in the paper cannot clear a stale cover.
    heading = text("\n".join(pages[0].splitlines()[:15])).split("Abstract", 1)[0]
    found = VERSION.search(heading)
    if not found or found[1] != version:
        issues.append(f"expected {version} on cover, saw {found[1] if found else 'no edition'}")
    for where, raw in [(f"page {i}", p) for i, p in enumerate(pages, 1)] + [
            (f"metadata {k}", str(v)) for k, v in metadata.items() if v]:
        cleaned = text(raw)
        if not cleaned:
            issues.append(f"inspect unreadable {where}")
        hit = MARKER.search(cleaned) or MARKER.search(raw)
        if hit:
            issues.append(f"inspect {where} for {hit[0].strip()!r}")
        if where.startswith("metadata") and any(v != version for v in VERSION.findall(cleaned)):
            issues.append(f"edition mismatch in {where}")
    return issues


def extract(raw):
    try:
        import pypdfium2 as pdf
    except ImportError:
        from pypdf import PdfReader
        doc = PdfReader(io.BytesIO(raw))
        return [p.extract_text() or "" for p in doc.pages], dict(doc.metadata or {})
    with pdf.PdfDocument(raw) as doc:
        return [p.get_textpage().get_text_bounded() for p in doc], doc.get_metadata_dict()


LAYOUT_END = "% End Project Lemma series layout\n"
TEMPLATE = Path(__file__).resolve().parents[1] / "assets/manuscript.tex"


def series_source(tex, number, version):
    layout, end, _ = TEMPLATE.read_text(encoding="utf-8").partition(LAYOUT_END)
    if not end or not tex.startswith(layout + end):
        raise ValueError("Restore the series layout from assets/manuscript.tex")
    if not re.fullmatch(r"\d{3,}", number):
        raise ValueError("Use a paper number such as 016")
    for key, value in (("PLnumber", number), ("PLversion", version)):
        if re.findall(r"(?m)^\\newcommand\{\\" + key + r"\}\{([^}]+)\}", tex) != [value]:
            raise ValueError(f"Expected {key} {value}")
    dates = re.findall(r"(?m)^\\date\{(\d{1,2} [A-Z][a-z]+ \d{4})\}", tex)
    if len(dates) != 1:
        raise ValueError("Supply a single manuscript date in day month year order")
    for field in (r"\title{", r"\author{", r"\maketitle", r"\begin{abstract}", r"\PLsubjects{"):
        if tex.split(LAYOUT_END, 1)[1].count(field) != 1:
            raise ValueError(f"Expected exactly one {field} after the series layout")
    return f"Project Lemma {number} {dates[0]} · Version {version}"


def series_pdf(raw, header):
    import pypdfium2 as pdf
    issues = []
    with pdf.PdfDocument(raw) as doc:
        for i, page in enumerate(doc, 1):
            view = page.get_textpage()
            if page.get_size() != (612, 792):
                issues.append(f"page {i} is not US Letter")
            if text(view.get_text_bounded(0, 735, 612, 792)) != header:
                issues.append(f"page {i} has the wrong running header")
            if text(view.get_text_bounded(0, 0, 612, 46)) != str(i) or \
                    text(view.get_text_bounded(290, 25, 322, 40)) != str(i):
                issues.append(f"page {i} needs a centered folio")
            if i == 1:
                cover = text(view.get_text_bounded(0, 0, 612, 735))
                if not re.search(r".+ Abstract .+ Keywords .+ Mathematics Subject Classification \(2020\)", cover):
                    issues.append("check title, abstract, keywords and MSC on the opening page")
    return issues


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("pdf", type=Path)
    parser.add_argument("--version", required=True)
    parser.add_argument("--series", metavar="NNN", help="check Project Lemma layout and adjacent paper.tex")
    args = parser.parse_args()
    raw = args.pdf.read_bytes()
    pages, metadata = extract(raw)
    issues = inspect(pages, metadata, args.version)
    if args.series is not None:
        try:
            source = args.pdf.with_name("paper.tex").read_text(encoding="utf-8")
            expected = series_source(source, args.series, args.version)
            issues.extend(series_pdf(raw, expected))
        except (ValueError, OSError, ImportError) as exc:
            raise SystemExit(f"Series check failed: {exc}") from exc
    print(hashlib.sha256(raw).hexdigest(), len(pages), "pages", args.pdf)
    if issues:
        raise SystemExit("\n".join(issues))
    print("Edition", args.version, "matched. Inspect the rendering before release.")


if __name__ == "__main__":
    main()
