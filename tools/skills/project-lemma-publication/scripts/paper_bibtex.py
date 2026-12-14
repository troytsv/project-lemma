"""BibTeX for one numbered Project Lemma edition."""

_TEX = str.maketrans({
    "&": r"\&", "%": r"\%", "#": r"\#", "$": r"\$", "_": r"\_",
    "{": r"\textbraceleft{}", "}": r"\textbraceright{}", "\\": r"\textbackslash{}",
    "~": r"\textasciitilde{}", "^": r"\textasciicircum{}",
})


def bibtex(number, title, authors, date, version, release_url) -> str:
    """CFF names and titles are plain UTF-8. The release URL is a verbatim field."""
    names = " and ".join(author.translate(_TEX) for author in authors)
    return (
        f"@techreport{{projectlemma{number}v{version},\n"
        f"  author = {{{names}}},\n"
        f"  title = {{{{{title.translate(_TEX)}}}}},\n"
        "  institution = {Project Lemma},\n"
        "  type = {Paper},\n"
        f"  number = {{{number}}},\n"
        f"  year = {{{date[:4]}}},\n"
        f"  date = {{{date}}},\n"
        f"  version = {{{version}}},\n"
        f"  note = {{Version {version}}},\n"
        f"  url = {{{release_url}}}\n"
        "}\n"
    )
