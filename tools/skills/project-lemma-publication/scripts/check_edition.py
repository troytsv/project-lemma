"""Screen the exact publication PDF. A clean result still requires visual review."""
import argparse
import ctypes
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
RELEASES = "https://github.com/troytsv/project-lemma/releases/tag/"
TEX_HEADING = re.compile(r"\\((?:sub)*section|(?:sub)?paragraph)\*?\s*\{([^{}]+)\}")
TEX_VERIFICATION = re.compile(r"\\(?:section\*\s*\{\s*Verification\s*\}|paragraph\s*\{\s*Verification\.\s*\})")
TEX_REFERENCES = re.compile(r"\\(?:bibliography\s*\{|begin\s*\{thebibliography\})")
TEX_INPUT = re.compile(r"\\(?:input|include)\s*\{([^{}]+)\}")
ROUTINE = (
    r"Statements and Declarations|Funding(?: and competing interests)?|"
    r"Competing interests|Conflicts? of interest|Correspondence"
)
AI_NAME = re.compile(r"\b(?:Codex|ChatGPT|GPT-[\w.]+|Claude|Gemini|Copilot|Grok|DeepSeek|Qwen)\b", re.I)
PDF_VERIFICATION = re.compile(r"(?m)^[ \t]*Verification(?:[ \t]*$|\.(?=[ \t]|$))")
PDF_CONTRIBUTIONS = re.compile(r"(?im)^[ \t]*Contributions\b")
PDF_REFERENCES = re.compile(r"(?im)^[ \t]*(?:References|Bibliography)[ \t]*$")
PDF_ROUTINE = re.compile(rf"(?im)^[ \t]*(?:\d+(?:\.\d+)*[ \t]+)?(?:{ROUTINE})(?:[.:]|[ \t]*$)")


def release_url(tag, version):
    if not re.fullmatch(r"[A-Za-z0-9][A-Za-z0-9._-]*-v" + re.escape(version), tag):
        raise ValueError(f"Expected a release tag ending in -v{version}")
    return RELEASES + tag


def manuscript_body(tex, paper_dir=None, inputs=()):
    tex = re.sub(r"(?<!\\)%[^\n]*", "", tex)
    _, document, body = tex.partition(r"\begin{document}")
    if document:
        tex = body.split(r"\end{document}", 1)[0]
    if paper_dir is None:
        return tex

    def expand(match):
        path = paper_dir / match[1].strip()
        if path.suffix != ".tex":
            path = path.with_name(path.name + ".tex")
        path = path.resolve()
        if not path.is_relative_to(paper_dir) or not path.is_file():
            return match[0]
        if path in inputs:
            raise ValueError(f"Recursive TeX input: {path.name}")
        return manuscript_body(path.read_text(encoding="utf-8"), paper_dir, (*inputs, path))

    return TEX_INPUT.sub(expand, tex)


def compact_source(tex, paper_dir=None):
    tex = manuscript_body(tex, paper_dir.resolve() if paper_dir is not None else None)
    headings = list(TEX_HEADING.finditer(tex))
    if any(re.fullmatch(ROUTINE, h[2].strip().rstrip(".:"), re.I) for h in headings):
        raise ValueError("Remove routine declaration headings from the house edition")
    credits = [h for h in headings if re.match(r"Contributions\b", h[2], re.I)]
    if len(credits) != 1 or credits[0][0] != r"\paragraph{Contributions.}":
        raise ValueError(r"Expected exactly one \paragraph{Contributions.}")
    reference = TEX_REFERENCES.search(tex)
    if reference is None or credits[0].end() >= reference.start():
        raise ValueError("Put Contributions before the bibliography")
    verification = list(TEX_VERIFICATION.finditer(tex))
    if len(verification) != 1 or verification[0].end() >= credits[0].start():
        raise ValueError(r"Use exactly one \section*{Verification} or \paragraph{Verification.} before Contributions")
    if re.search(r"\\(?:appendix\b|section\s*\{)", tex[verification[0].end():reference.start()]):
        raise ValueError("Finish the numbered sections and appendices before Verification")
    body = tex[credits[0].end():reference.start()]
    body = re.split(r"\n[ \t]*\n|\\par\b|" + TEX_HEADING.pattern, body, maxsplit=1)[0]
    if not AI_NAME.search(body):
        raise ValueError("Name the AI contributor in the Contributions paragraph")


def compact_pdf(pages, uris, expected_url):
    issues = []
    rendered = "\n".join(unicodedata.normalize("NFKC", p).replace("\r\n", "\n") for p in pages)
    if PDF_ROUTINE.search(rendered):
        issues.append("Remove routine declaration headings from the rendered house edition")
    credits = list(PDF_CONTRIBUTIONS.finditer(rendered))
    reference = PDF_REFERENCES.search(rendered)
    if len(credits) != 1:
        issues.append("Expected exactly one rendered Contributions. paragraph")
    elif reference is None or credits[0].end() >= reference.start():
        issues.append("Put rendered Contributions before the references")
    else:
        verification = list(PDF_VERIFICATION.finditer(rendered))
        if len(verification) != 1 or verification[0].end() >= credits[0].start():
            issues.append("Put exactly one unnumbered Verification heading before rendered Contributions")
        body = rendered[credits[0].end():reference.start()]
        if not re.match(r"\.[ \t]+\S", body) or not AI_NAME.search(body):
            issues.append("Use a rendered run-in Contributions. paragraph naming the AI contributor")
    if expected_url not in uris:
        issues.append(f"Missing clickable PDF annotation for {expected_url}")
    return issues


def pdf_uris(raw):
    import pypdfium2 as pdf
    from pypdfium2 import raw as api

    uris = set()
    with pdf.PdfDocument(raw) as doc:
        for page in doc:
            position = ctypes.c_int()
            link = api.FPDF_LINK()
            while api.FPDFLink_Enumerate(page.raw, ctypes.byref(position), ctypes.byref(link)):
                action = api.FPDFLink_GetAction(link)
                if not action or api.FPDFAction_GetType(action) != api.PDFACTION_URI:
                    continue
                size = api.FPDFAction_GetURIPath(doc.raw, action, None, 0)
                if size:
                    buffer = ctypes.create_string_buffer(size)
                    api.FPDFAction_GetURIPath(doc.raw, action, buffer, size)
                    uris.add(buffer.value.decode("utf-8", errors="replace"))
    return uris


def series_source(tex, number, version, release_tag=None, paper_dir=None):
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
    if release_tag is not None:
        release_url(release_tag, version)
        compact_source(tex, paper_dir)
        body = manuscript_body(tex, paper_dir.resolve() if paper_dir is not None else None)
        if len(re.findall(r"\\PLreferences\b", body)) != 1 or not re.search(
                r"\\PLreferences\s*(?:\\bibliographystyle\s*\{[^{}]+\}\s*)?" + TEX_REFERENCES.pattern, body):
            raise ValueError(r"Use \PLreferences before the bibliography")
    return f"Project Lemma {number} {dates[0]} · Version {version}"


def presentation_source(tex, paper_dir=None):
    """Check the mathematical close and conventional display labels before typesetting."""
    body = manuscript_body(tex, paper_dir.resolve() if paper_dir is not None else None)
    before = TEX_VERIFICATION.split(body, maxsplit=1)[0]
    for heading in ("Related work", "Concluding remarks"):
        names = re.findall(r"\\(?:section|paragraph|page)\*?\s*\{([^{}]+)\}", before)
        if sum(bool(re.match(heading + r"\b", title, re.I)) for title in names) != 1:
            raise ValueError(f"Expected one {heading} heading before Verification")
    labels = re.findall(r"\\(?:label|datatitle|figtitle|figcap|tabcap)\{((?:tab|tbl|fig|alg):[^{}]+)\}", body)
    cited = set(re.findall(r"\\(?:ref|autoref|cref|Cref)\*?\{([^{}]+)\}", body))
    targets = {item.strip() for group in cited for item in group.split(",")}
    for label in labels:
        if label not in targets:
            raise ValueError(f"Unreferenced display {label}")


def presentation_pdf(pages, expected_url):
    """A hyperlink alone is insufficient for a reader with a printed copy."""
    rendered = "\n".join(unicodedata.normalize("NFKC", p).replace("\r\n", "\n") for p in pages)
    verification = PDF_VERIFICATION.search(rendered)
    credit = PDF_CONTRIBUTIONS.search(rendered)
    if not verification or not credit or verification.end() >= credit.start():
        return ["Cannot identify the rendered Verification note"]
    issues = []
    front = rendered[:verification.start()]
    for heading in ("Related work", "Concluding remarks"):
        if text(heading) not in text(front):
            issues.append(f"Missing rendered {heading} heading")

    def occurrences(value):
        value = "".join(value.split()).replace("\u00ad", "").replace("\x02", "")
        return len(re.findall(re.escape(expected_url) + r"(?![\d_-]|\.\d)", value))

    if occurrences(rendered) != 1 or occurrences(rendered[verification.end():credit.start()]) != 1:
        issues.append(f"Print {expected_url} once in Verification")
    if re.search(r"\bDOI\.\s*(?:$|\n)", rendered):
        issues.append("Resolve the empty DOI in the bibliography")
    return issues


def series_metadata(metadata, cover):
    """Check embedded PDF fields against the rendered opening, excluding the header."""
    issues = []
    fields = {}
    for key in ("Title", "Author", "Subject", "Keywords"):
        value = text(metadata.get(key) or "")
        if (not any(c.isalnum() for c in value) or "\ufffd" in value
                or value.casefold() == f"draft {key.lower()}"):
            issues.append(f"Missing or unreadable PDF metadata {key}")
        fields[key] = value

    def comparable(s):
        # Allow typeset apostrophes, dashes, ligatures and line wrapping.
        return text(s).translate(str.maketrans("’–‐", "'--")).replace("- ", "-")

    opening = cover.replace("\r\n", "\n").split("\nAbstract", 1)[0]
    lines = [comparable(line) for line in opening.splitlines() if line.strip()]
    author = comparable(fields["Author"])
    if author not in lines:
        issues.append("PDF metadata Author must match the opening byline")
    elif comparable(" ".join(lines[:lines.index(author)])) != comparable(fields["Title"]):
        issues.append("PDF metadata Title must match the opening title")
    printed = re.search(r"\bKeywords\s+(.+?)\s+Mathematics Subject Classification \(2020\)", text(cover))
    if printed:
        def terms(s):
            return {comparable(t).casefold() for t in re.split("[,;]", s) if t.strip()}
        if not terms(printed[1]) <= terms(fields["Keywords"]):
            issues.append("PDF metadata Keywords must include the printed keywords")
        for code in re.findall(r"\b\d\d(?:[A-Z]|-)\d\d\b", fields["Keywords"]):
            if code not in text(cover)[printed.end():]:
                issues.append(f"PDF metadata Keywords include unprinted MSC code {code}")
    return issues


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
                cover = view.get_text_bounded(0, 0, 612, 735)
                issues.extend(series_metadata(doc.get_metadata_dict(), cover))
                if not re.search(r".+ Abstract .+ Keywords .+ Mathematics Subject Classification \(2020\)", text(cover)):
                    issues.append("check title, abstract, keywords and MSC on the opening page")
    return issues


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("pdf", type=Path)
    parser.add_argument("--version", required=True)
    parser.add_argument("--series", metavar="NNN", help="check Project Lemma layout and adjacent paper.tex")
    parser.add_argument("--release-tag", metavar="TAG", help="exact GitHub release tag for the series edition")
    args = parser.parse_args()
    if (args.series is None) != (args.release_tag is None):
        parser.error("--series and --release-tag must be supplied together")
    raw = args.pdf.read_bytes()
    pages, metadata = extract(raw)
    issues = inspect(pages, metadata, args.version)
    if args.series is not None:
        try:
            source = args.pdf.with_name("paper.tex")
            expected = series_source(
                source.read_text(encoding="utf-8"), args.series, args.version, args.release_tag, source.parent
            )
            presentation_source(source.read_text(encoding="utf-8"), source.parent)
            issues.extend(presentation_pdf(pages, release_url(args.release_tag, args.version)))
            issues.extend(series_pdf(raw, expected))
            issues.extend(compact_pdf(pages, pdf_uris(raw), release_url(args.release_tag, args.version)))
        except (ValueError, OSError, ImportError) as exc:
            raise SystemExit(f"Series check failed: {exc}") from exc
    print(hashlib.sha256(raw).hexdigest(), len(pages), "pages", args.pdf)
    if issues:
        raise SystemExit("\n".join(issues))
    print("Edition", args.version, "matched. Inspect the rendering before release.")


if __name__ == "__main__":
    main()
