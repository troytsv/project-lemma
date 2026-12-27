"""The HTML and the two indexes are views of versioned, public verification receipts."""
from hashlib import sha256
from html import escape as esc
import json
import re
from urllib.parse import urlsplit

from catalogue_check import SITE
from verification_history import history, previous_receipts
from verification_receipts import PUBLIC, assemble, encode

KERNEL = {"lean": "Lean kernel", "lean-replay": "Lean + replay", "second-partial": "Second kernel in part",
          "second-full": "Additional kernels", "unknown": "Scope unclear"}
BUILD = {"fresh": "Clean build", "supplemental": "Supplemental", "documented": "See record",
         "unknown": "Unspecified"}
REVIEW = {"peer": "Peer review", "human": "Human review", "external-ai": "Cross-model AI", "ai": "AI checks"}


def label(url):
    path = urlsplit(url).path
    if "/actions/runs/" in path:
        return "Run " + path.split("/runs/")[1].split("/")[0]
    if url.startswith("https://palomar-registry.org/"):
        return "Palomar record"
    bits = path.split("/")
    return f"{bits[-2]}/{bits[-1]} · {bits[4][:7]}"


def statement(text):
    # Keep the original type verbatim when copied from a multiline HTML display.
    return re.sub(r" (?=\n)", "&#32;", esc(text))


def inventories(item):
    main = item["contracts"]
    return [main, *main.get("additional", [])]


def statement_count(item):
    return sum(len(group["claims"]) for group in inventories(item))


def line(item):
    n, tag, title = item["number"], item["tag"], esc(item["title"])
    evidence, links = item["evidence"], item["links"]
    proof, release = item["proof_revision"], item["release_commit"]
    edition = tag.rsplit("-", 1)[1]
    total = statement_count(item)
    control = evidence["controls_kind"]
    count = evidence["control_count"]
    tests = f"{count} recorded" if count is not None else (
        "Recorded" if control == "observed" else "Unreported")
    kinds = evidence["review_kinds"]
    review = next((t for k, t in REVIEW.items() if k in kinds), "Unreported")
    build, kernel = BUILD[evidence["build_kind"]], KERNEL[evidence["kernel_kind"]]
    basis = "Earlier proof" if proof != release else "At release"
    different = "yes" if proof != release else "no"
    hosted = item["hosted"]
    sources = "\n".join(f'            <li><a href="{esc(url)}">{esc(label(url))}</a></li>'
                        for url in evidence["sources"])
    notes = "\n".join(f'          <dt>{name}</dt><dd>{esc(evidence[key])}</dd>'
                      for key, name in [("scope", "Proved in Lean"), ("outside", "Scope and limits"),
                                        ("build", "Rebuild"), ("kernel", "Kernel and audits"),
                                        ("controls", "Negative controls"), ("review", "Review")])
    statements = []
    for i, group in enumerate(inventories(item)):
        if i == 0:
            heading = (f'<a href="{esc(links["statement"])}">Statement file</a> · '
                       f'<a href="{esc(group["url"])}">Pinned inventory</a>')
        else:
            heading = f'<a href="{esc(group["url"])}">{esc(label(group["url"]))}</a>'
        statements.extend([f'          <p>{heading}</p>', '          <ol>'])
        statements.extend(
            f'            <li><code>{esc(c["theorem"])}</code> <small>{esc(c["id"])}</small>'
            f'<pre>{statement(c["type"])}</pre></li>' for c in group["claims"])
        statements.append('          </ol>')
    body = "\n".join(statements)
    return f"""    <details class="paper" id="paper-{n}" data-tests="{control}" data-reuse="{different}"
        data-kernel="{evidence['kernel_kind']}" data-review="{' '.join(kinds)}">
      <summary>
        <span class="work"><span class="ref">{n}</span><span>{title}<small>{edition} · {release[:8]}</small></span></span>
        <span><i>Lean</i>{total} statement{'s' if total != 1 else ''}<small>{kernel}</small></span>
        <span><i>Proof run</i>{build}<small>{basis}</small></span>
        <span><i>Controls</i>{tests}</span>
        <span><i>Review</i>{review}</span>
      </summary>
      <div class="record">
        <nav class="links" aria-label="Paper {n}">
          <a href="../papers/{n}/">Read paper {n}</a>
          <a href="{esc(links['release'])}">Release {edition}</a>
          <a href="{esc(hosted['url'])}">Passed run · {len(hosted['jobs'])} jobs</a>
          <a href="receipts/{tag}.json">Receipt (JSON)</a>
          <a href="#paper-{n}">Permalink</a>
        </nav>
        <dl>
{notes}
          <dt>Revisions</dt><dd>Release <a href="{PUBLIC}/commit/{release}"><code>{release[:12]}</code></a> · Proof <a href="{PUBLIC}/commit/{proof}"><code>{proof[:12]}</code></a> · Lean {esc(item['pins']['lean']['pin'].split(':')[-1])}</dd>
        </dl>
        <details class="theorems">
          <summary>Exact Lean statements ({total})</summary>
{body}
        </details>
        <details>
          <summary>Supporting records</summary>
          <ul>
{sources}
          </ul>
        </details>
      </div>
    </details>"""


def render(receipts, version_count):
    papers = sorted(receipts.values(), key=lambda row: row["number"], reverse=True)
    count = len(papers)
    total = sum(statement_count(p) for p in papers)
    reused = sum(p["basis"] == "earlier-proof" for p in papers)
    sections = "\n".join(line(paper) for paper in papers)
    return f"""<!doctype html>
<html lang="en">
<head>
  <meta charset="utf-8">
  <meta name="viewport" content="width=device-width, initial-scale=1">
  <title>Verification · Project Lemma</title>
  <meta name="description" content="Compare the Lean statements, proof runs, negative controls, review and limitations of every published Project Lemma paper.">
  <link rel="canonical" href="{SITE}verification/">
  <link rel="alternate" type="application/json" href="index.json" title="Verification receipts">
  <link rel="stylesheet" href="../journal.css">
  <link rel="stylesheet" href="register.css">
  <script src="filter.js" defer></script>
</head>
<body>
<main class="register">
  <nav class="crumbs" aria-label="Project">
    <a href="../">Project Lemma</a><a href="../#preprints">All papers</a><a href="../topics/">Subjects</a>
    <span>Verification</span>
  </nav>
  <header>
    <h1>Verification by paper</h1>
    <p class="intro">Open a paper to see exactly what Lean proves, which claims rely on other arguments and how the result was checked.</p>
    <p class="figures"><strong>{count}</strong> papers <span>·</span> <strong>{total:,}</strong> checked statements <span>·</span> <span class="reuse"><strong>{reused}</strong> editions reuse an earlier proof</span></p>
    <details class="key">
      <summary>How to read the evidence</summary>
      <p>Each row covers the latest published edition. A statement is an entry in its formal inventory. Several entries can support one printed theorem. The same statement can appear in more than one paper.</p>
      <p>A clean build compiles the project’s Lean sources. It can reuse pinned library objects. A revised article can cite that build if the proof is unchanged. An audit checks declarations and assumptions. A second kernel is a separate implementation. The record identifies its coverage.</p>
      <p>Negative controls test whether a check catches a changed statement, invalid input or damaged certificate. Counts cover the tests described in each record and vary in scope. Unreported means the cited records do not establish that check.</p>
      <p>AI checks can involve the same model family that helped develop the proof. Cross-model AI means a different model family also reviewed the work. Peer review requires separate evidence. A successful run alone cannot certify the translation from the printed claim to its Lean statement.</p>
    </details>
  </header>
  <div class="filters" hidden>
    <label>Find a paper<input type="search" placeholder="Number, title or theorem" autocomplete="off" id="query"></label>
    <label>Show<select id="evidence">
      <option value="">All evidence</option>
      <option value="reused">Earlier proof revision</option>
      <option value="replay">Additional kernel checks</option>
      <option value="observed">Recorded negative controls</option>
      <option value="unknown">Controls unreported</option>
      <option value="external-ai">Cross-model AI review</option>
      <option value="human">Human or peer review</option>
    </select></label>
    <button type="button" id="reset">Clear</button><output aria-live="polite">{count} papers</output>
  </div>
  <div class="columns" aria-hidden="true">
    <span>Paper and release</span><span>Lean statements</span><span>Proof run</span><span>Controls</span><span>Review</span>
  </div>
  <div id="records">
{sections}
  </div>
  <p id="none" hidden>No papers match. Try clearing the filters.</p>
  <footer>
    <a href="index.json">Receipt index (JSON)</a>
    <a href="history.json">All {version_count} releases (JSON)</a>
    <a href="{PUBLIC}/blob/main/editions/verification/README.md">Format and checks</a>
    <a href="../#preprints">All papers</a>
  </footer>
</main>
</body>
</html>
""".encode()


def generate(root, rows, releases, inputs):
    base = root / "docs/verification"
    issued = assemble(root, rows, releases, inputs)
    versions = history(root, rows, inputs.releases)
    previous = previous_receipts(root)
    if previous.keys() - {v["tag"] for v in versions}:
        raise ValueError("Missing previously published edition in verification history")
    files = {base / "index.html": render(issued, len(versions))}
    index = []
    for n, entry in issued.items():
        tag = entry["tag"]
        path = f"receipts/{tag}.json"
        data = files[base / path] = encode(entry)
        index.append({"number": n, "title": entry["title"], "tag": tag, "receipt": path,
                      "sha256": sha256(data).hexdigest(), "release_commit": entry["release_commit"],
                      "proof_revision": entry["proof_revision"], "statements": statement_count(entry)})
    for v in versions:
        name = f"receipts/{v['tag']}.json"
        path = base / name
        if path not in files and (v["tag"] in previous or path.exists()):
            if not path.is_file() or path.is_symlink():
                raise ValueError(f"Missing historical receipt at {name}")
            raw = path.read_bytes()
            if sha256(raw).hexdigest() != previous.get(v["tag"]):
                raise ValueError(f"Historical receipt differs from the committed history at {name}")
            archived = json.loads(raw)
            keys = ("number", "tag", "release_commit", "archive", "pdf_sha256", "published", "proof_revision")
            if (any(v[k] != archived[k] for k in keys)
                    or any(v[k] != archived["links"][k] for k in ("release", "verification"))):
                raise ValueError(f"Historical receipt disagrees with release at {name}")
            files[path] = raw
        if path in files:
            v.update(receipt=name, sha256=sha256(files[path]).hexdigest())
    past = files[base / "history.json"] = encode({"schema": 1, "editions": versions})
    files[base / "index.json"] = encode({"schema": 1, "papers": index,
                                        "history": "history.json", "history_sha256": sha256(past).hexdigest()})
    return files
