from html import escape
import json

SITE = "https://troytsv.github.io/project-lemma/"
CARD = SITE + "assets/og-card.png"
ALT = "Project Lemma, mathematical preprints by Troy Valiyaparampil, with the Petersen graph."
AUTHOR = "Troy Valiyaparampil"
ORCID = "https://orcid.org/0009-0009-3573-9175"
PERSON = {
    "@type": "Person", "@id": SITE + "#troy-valiyaparampil", "name": AUTHOR,
    "sameAs": [ORCID, "https://github.com/troytsv"],
}


def preview(title, description, canonical, *, kind="website"):
    title, description = escape(title), escape(description)
    root = "../" * canonical.removeprefix(SITE).count("/")
    return f"""  <meta name="description" content="{description}">
  <meta property="og:site_name" content="Project Lemma">
  <meta property="og:title" content="{title}">
  <meta property="og:description" content="{description}">
  <meta property="og:url" content="{escape(canonical)}">
  <meta property="og:type" content="{kind}">
  <meta property="og:image" content="{CARD}">
  <meta property="og:image:width" content="1280">
  <meta property="og:image:height" content="640">
  <meta property="og:image:alt" content="{ALT}">
  <meta name="twitter:card" content="summary_large_image">
  <meta name="twitter:title" content="{title}">
  <meta name="twitter:description" content="{description}">
  <meta name="twitter:image" content="{CARD}">
  <meta name="twitter:image:alt" content="{ALT}">
  <link rel="icon" href="{root}favicon.ico" sizes="16x16 32x32 48x48 96x96">
  <link rel="icon" href="{root}favicon.png" type="image/png" sizes="96x96">
  <link rel="icon" href="{root}favicon.svg" type="image/svg+xml" sizes="any">"""


def home_metadata():
    title = "Project Lemma | Mathematical Research by Troy Valiyaparampil"
    description = ("Read Project Lemma’s mathematical preprints by Troy Valiyaparampil, with Lean proofs "
                   "and reproducible results in combinatorics, graph theory and additive number theory.")
    graph = {"@context": "https://schema.org", "@graph": [
        {"@type": "WebSite", "@id": SITE + "#site", "url": SITE, "name": "Project Lemma",
         "author": {"@id": PERSON["@id"]}},
        {"@type": "CollectionPage", "@id": SITE, "url": SITE, "name": "Project Lemma",
         "description": description, "isPartOf": {"@id": SITE + "#site"}, "author": {"@id": PERSON["@id"]}},
        PERSON,
    ]}
    return f"""  <title>{escape(title)}</title>
{preview(title, description, SITE)}
  <script type="application/ld+json">
{json.dumps(graph, ensure_ascii=False, indent=2)}
  </script>"""
