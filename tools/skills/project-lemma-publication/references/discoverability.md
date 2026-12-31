# Helping readers find a paper

## Subject index

Start from the investigation’s reader question and the published paper. Keep proposed entries private until the corresponding release exists. Check the tag, PDF, statement, authors, date and proof receipt together. A later proof on the default branch can answer a different question.

Use `tools/skills/project-lemma-publication/assets/reading_paths.json` in the **public checkout**. Follow the existing schema and reading order.

- Each entry in `topics` has a unique `slug` such as `petersen-graphs`, a distinct descriptive `title`, a short `intro` explaining the subject and a nonempty, ordered `papers` list. Lead with the most useful starting paper. Link related work from each article.
- Give each released investigation exactly one entry with its three-digit string `id`, exact release `tag`, one short `question` ending in `?`, a self-contained `answer` and a nonempty list of distinct `keywords`. Choose terms used in the literature, including relevant conjecture names or synonyms. Keep hypotheses, exceptions, attribution and the limits of a partial result visible.
- When the release summary needs a shorter explanation, add a plain-text `description` to that exact entry. Read it alone. Name the subject and the result, keep material conditions and credit, then check the homepage, both GitHub indexes and the article preview together. Review the text before advancing the tag. Keep the full citation title and abstract.
- For example, 016 at `petersen-gap-conjecture-v1.0.1` asks how many labels distinguish neighbouring gaps. Its answer defines a gap and includes the two four-label exceptions, P(3,1) and P(6,2). “Vertex-gap number” helps a specialist find it. Test a version mismatch too. An entry for 020 v1 must omit claims introduced in v2.

## Paper and PDF

Keep display mathematics in LaTeX. Link the machine-readable tagged TeX source from the canonical article and show its full abstract as accessible HTML without a click, sign-in or script. Compare negations, quantifiers, bounds and names directly with the TeX and rendered PDF, without relying on OCR.

Link the article to its short explanation in Topics. Keep the question and answer there once. Check the catalogue result on its own for missing hypotheses. Match citation metadata to the paper’s title, actual authors, publication date and direct same-site PDF URL. Keep the AI contribution statement accessible. Report Lean verification, AI checks and any documented human peer review separately.

Follow ordinary HTML links from the homepage through “Browse by subject” (`topics/`) to the article and PDF. Check the guide, worked example, prior work, proof and release links. Check the canonical URLs and sitemap.

Check text extraction in two different PDF readers and visually inspect the same passage. Search for the title and a distinctive phrase. Check minus signs, inequalities and exponents in copied text. If a glyph drops out, record which reader failed, give a faithful plain-language rendering on the page and investigate the source for the next authorized edition. Preserve released bytes. [Google Scholar inclusion guidance](https://scholar.google.com/intl/en/scholar/inclusion.html) describes technical requirements. Record what was tested without promising indexing.

## Edition citations and page dates

Use the dated edition in the tagged citation file for the visible date, citation publication date, structured publication date and BibTeX. Identify the edition by its release URL. Record the release upload separately as the online date. Keep stable article and PDF links. Check the actual byline before adding an ORCID. Leave earlier tags and assets intact.

For a new edition, inspect the embedded PDF title, author, descriptive subject and keywords with the series check. Include the printed keywords. Additional search terms and MSC codes from the paper are welcome. Review the extracted subject for substance. Correct older omissions when revising the paper.

Use the generator from the current public checkout. Replace YYYY-MM-DD in the release command with the reviewed date of the substantive page changes. Review the affected paths in `assets/page_dates.json` and `docs/sitemap.xml`. A build alone cannot supply this date. The helper preserves dates for unchanged pages and omits an unknown date. Omit `--changed-on` for an undated preview or a check. Keep one canonical article per paper in the sitemap with a direct PDF link on the article.

Check the individual BibTeX file against the visible entry and the catalogue download. Follow both GitHub indexes to the article and the tagged release. Verify highlighted results against the current papers, including any restrictions. Keep the full list usable without JavaScript. After deployment compare the live article, bibliography and PDF to the checked files.

Link the canonical article from each new reader’s guide, PDF and release description alongside the versioned source. For a companion page, include a description, instructions and links back to the article and PDF. Give a distinct page its own canonical URL. Check these links after Pages deploys. Revise tagged companions and PDFs only with the next authorized edition.

For an authorized ORCID update, check the signed-in works list for existing editions before import. Match by title and release family as well as exact URL. A new tag alone is no reason to create another work. For a batch, preview one entry first, then check title, author, year, type and release link. Reload the record before retrying any missing entries. Apply visibility only to the agreed works, preserve the account default and compare public records to the intended catalogue.

For each graph or data link, verify who created the file and which licence covers that specific material. Record the source of the grant in LICENSING.md and show the credit and licence alongside the download. Treat external catalogue pages as WebPage links. Never infer rights from an uploader, a manuscript licence or a public download. Run `py -3 -B tools/check_delivery.py --catalogue` in the public checkout before publishing. It checks every nested Dataset for a named creator and licence URL. Confirm the actual terms and file identity separately.

After deployment, verify the [host declaration](https://troytsv.github.io/robots.txt), [primary XML sitemap](https://troytsv.github.io/project-lemma/sitemap.xml), homepage link, self-canonical HTML and indexing directives. Generate the existing text sitemap from the same ordered URLs and compare both live copies. Keep XML as the sole host declaration. Never resubmit for routine releases. A successful public fetch does not establish Google ingestion.

Use `site_metadata.py` for preview tags. Check navigation as extracted text, the visible author links against the structured author, and the absolute preview URL on each canonical page. Use the same Petersen graph from `docs/favicon.svg` for the masthead, bitmap icons and card. Compare the marks at a common size. Check the GitHub preview separately when the artwork changes.

For a verified Hexagon preprint, pair the versioned identifier with its exact Project Lemma edition in `paper_pages.HEXAGON_WORKS`. Follow the stable link and compare the destination’s canonical and PDF citation with the recorded version. Keep registrations, discussions and earlier editions distinct from the article and author.

Record search discovery, crawl, selected canonical and indexing separately. A recrawl request is optional and its acknowledgement proves only receipt. Avoid repeated requests and automatic resubmissions. Treat Scholar, registry deposits and author profiles independently.

## Reproduction and scope

Run the [public checkout commands](release.md#public-landing-pages) with complete local tags. A saved release list alone still requires Actions lookups. Use a pinned input capture for network-free replay. Missing asset digests or exact attempts must be resolved before replacing the site. Check the generated catalogue, shared stylesheet and both index tables in the same change.

The publication lead maintains the plain question in `assets/reading_paths.json` and related links in `paper_pages.READ_NEXT`. Add a worked example only when the reader needs it. Put reviewed HTML under `templates/<full-release-tag>.html` with a test for its precise hypotheses and source. A new edition drops the old example by default. Recheck inbound links and the page without JavaScript. The abstract, citation and verification must stand alone. Inspect a narrow viewport, keyboard navigation, copy failure and the actual download. Keep the original author, version, proof revision and source links visible in static HTML.

If a legacy checkout lacks the subject asset or generator support, preserve its layout and stage the entry for the current public checkout. An older installed generator can update only part of the site. Keep ordinary GitHub releases independent of optional archives. Follow the [destination policies](platforms.md) and obtain separate explicit authorization before external submission, account changes or outreach.
