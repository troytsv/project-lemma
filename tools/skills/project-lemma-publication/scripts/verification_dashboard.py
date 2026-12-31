"""The HTML and the two indexes are views of versioned, public verification receipts."""
from hashlib import sha256
from html import escape as esc
import json
import re
from urllib.parse import urlsplit

from catalogue_check import SITE
from catalogue_inputs import INTERVAL_SOURCE, INTERVAL_STEPS
from referee_evidence import required_jobs
from verification_history import history, previous_receipts
from verification_receipts import PUBLIC, assemble, encode
from site_metadata import preview

KERNEL = {"lean": "Lean kernel", "lean-replay": "Lean + replay", "second-partial": "Second kernel in part",
          "second-full": "Additional kernels", "unknown": "Scope unclear"}
BUILD = {"fresh": "Clean build", "supplemental": "Supplemental", "documented": "See record",
         "unknown": "Unspecified"}
REVIEW = {"external-ai": "Cross-model AI review", "peer": "Peer review", "human": "Human review", "ai": "AI checks"}
PALOMAR = {"preflight": "Preflight passed", "verified": "Verification passed", "registered": "Registered"}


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


def quantity(count, noun):
    return f"{count:d} {noun}{'' if count == 1 else 's'}"


def dated(record):
    day = esc(record["date"])
    return f'<time datetime="{day}">{day}</time>'


def notes(item):
    evidence, extra = item["evidence"], item.get("supplement", {})
    rows = [("Proved in Lean", esc(evidence["scope"])), ("Scope and limits", esc(evidence["outside"]))]
    if "controls" not in extra or evidence["controls_kind"] == "observed":
        rows.append(("Negative controls", esc(evidence["controls"])))
    if "controls" in extra:
        c = extra["controls"]
        version = esc(c["tested_tag"].rsplit("-v", 1)[1])
        rows.append((f"Tests on v{version}", f'{esc(c["summary"])} <a href="{esc(c["url"])}">Tests and results</a>'))
    if "palomar" in extra:
        p = extra["palomar"]
        rows.append(("Palomar", f'<a href="{esc(p["url"])}">{PALOMAR[p["status"]]}</a> · '
                     f'<a href="{esc(p["proof_url"])}">Checked source</a> · '
                     f'{quantity(p["count"], "comparison")}. {esc(p["summary"])}'))
    def items(pairs):
        return "\n".join(f'          <dt>{name}</dt><dd>{body}</dd>' for name, body in pairs)

    return items(rows[:2]), items(rows[2:])


def passed_run(item):
    """Render only the accepted attempt. Assembly checks the underlying workflow and steps."""
    run, ref, proof = item["hosted"], item["records"], item["proof_revision"]
    jobs = run["jobs"]
    names = {job["name"]: job["id"] for job in jobs}
    needed = INTERVAL_STEPS.keys() if proof == INTERVAL_SOURCE else required_jobs(item["number"])
    result = ref["proof_workflow_result"]
    revision = proof
    if result:
        supplemental = result["supplemental"]
        revision = supplemental["workflow_head"]
        if (result["proof_revision"] != proof or supplemental["run_id"] != ref["run_id"]
                or supplemental["conclusion"] != "success" or supplemental["job_ids"] != names):
            raise ValueError("Unconfirmed supplemental proof")
    attempt = ref["attempt"] or 1
    root = f"{PUBLIC}/actions/runs/{ref['run_id']}"
    url = f"{root}/attempts/{attempt}"
    if (run["conclusion"] != "success" or run["workflow_commit"] != revision
            or (run["run_id"], run["attempt"], run["url"]) != (ref["run_id"], attempt, url)
            or item["links"]["verification"] != (root if result and ref["attempt"] is None else url)
            or bool(result) != (item["evidence"]["build_kind"] == "supplemental")
            or not needed <= names.keys() or len(names) != len(jobs)
            or len(set(names.values())) != len(jobs)
            or any(job["conclusion"] != "success" for job in jobs)):
        raise ValueError(f"Unconfirmed proof run for {item['tag']}")
    return run


def line(item):
    n, tag, title = item["number"], item["tag"], esc(item["title"])
    evidence, links = item["evidence"], item["links"]
    proof, release = item["proof_revision"], item["release_commit"]
    edition = tag.rsplit("-", 1)[1]
    total = statement_count(item)
    extra = item.get("supplement", {})
    control = evidence["controls_kind"]
    count = evidence["control_count"]
    tests = f"{count} recorded" if count is not None else (
        "Recorded" if control == "observed" else "Unreported")
    if "controls" in extra:
        c = extra["controls"]
        tests_extra = quantity(c["count"], "type test")
        tests = (f'{tests}<small>{tests_extra} · {dated(c)}</small>' if control == "observed"
                 else f'{tests_extra}<small>{dated(c)}</small>')
        control = "observed"
    kinds = overview(item)["review_kinds"]
    review = next((t for k, t in REVIEW.items() if k in kinds), "Unreported")
    kernel_kind = evidence["kernel_kind"]
    build, kernel = BUILD[evidence["build_kind"]], KERNEL[kernel_kind]
    comparison_line = ""
    replayed = "yes" if kernel_kind == "lean-replay" else "no"
    if "palomar" in extra:
        # The filter includes these checks. Keep the original kernel label and statement count.
        kernel_kind = "second-selected"
        phase = {"preflight": "preflight", "verified": "verified", "registered": "registered"}
        comparison = extra["palomar"]
        comparison_line = (f'<small>Palomar {phase[comparison["status"]]} · '
                           f'{quantity(comparison["count"], "target")}</small>')
    basis = "Earlier proof" if proof != release else "At release"
    different = "yes" if proof != release else "no"
    hosted = passed_run(item)
    sources = "\n".join(f'            <li><a href="{esc(url)}">{esc(label(url))}</a></li>'
                        for url in evidence["sources"])
    scope, detail = notes(item)
    definitions = [url for url in evidence["sources"] if url.endswith("/Specification.lean")]
    statements = []
    for i, group in enumerate(inventories(item)):
        if i == 0:
            heading = (f'<a href="{esc(links["statement"])}">Statement file</a> · '
                       f'<a href="{esc(group["url"])}">Pinned inventory</a>')
        else:
            heading = f'<a href="{esc(group["url"])}">{esc(label(group["url"]))}</a>'
        if i == 0 and len(definitions) == 1:
            heading += f' · <a href="{esc(definitions[0])}">Definitions</a>'
        statements.extend([f'          <p>{heading}</p>', '          <ol>'])
        for claim in group["claims"]:
            # Editorial editions can share the same proof and its pinned inventories.
            key = esc(claim["id"])
            anchor = f"stmt-{n}-{proof}-{key}"
            statements.append(
                f'            <li id="{anchor}"><code>{esc(claim["theorem"])}</code> '
                f'<a href="#{anchor}"><small>{key}</small></a>'
                f'<pre>{statement(claim["type"])}</pre></li>')
        statements.append('          </ol>')
    body = "\n".join(statements)
    return f"""    <details class="paper" id="paper-{n}" data-tests="{control}" data-reuse="{different}"
        data-kernel="{kernel_kind}" data-replayed="{replayed}" data-review="{' '.join(kinds)}">
      <summary>
        <span class="work"><span class="ref">{n}</span><span>{title}<small>{edition} · {release[:8]}</small></span></span>
        <span><i>Lean</i>{quantity(total, "statement")}<small>{kernel}</small>{comparison_line}</span>
        <span><i>Proof run</i>Passed<small>{build} · {basis}</small></span>
        <span><i>Controls</i>{tests}</span>
        <span><i>Review</i>{review}</span>
      </summary>
      <div class="record">
        <dl class="scope">
{scope}
        </dl>
        <nav class="links" aria-label="Paper {n}">
          <a href="../papers/{n}/">Read paper {n}</a>
          <a href="{esc(links['pdf'])}">PDF</a>
          <a href="{esc(links['release'])}">Release {edition}</a>
          <a href="{esc(hosted['url'])}">Passed run · {quantity(len(hosted["jobs"]), "job")}</a>
          <a href="receipts/{tag}.json">Receipt (JSON)</a>
          <a href="#paper-{n}">Permalink</a>
        </nav>
        <dl>
{detail}
        </dl>
        <details class="theorems">
          <summary>Exact Lean statements ({total})</summary>
{body}
        </details>
        <details>
          <summary>Proof run and supporting records</summary>
          <dl>
            <dt>Rebuild</dt><dd>{esc(evidence["build"])}</dd>
            <dt>Kernel and audits</dt><dd>{esc(evidence["kernel"])}</dd>
            <dt>Revisions</dt><dd>Release <a href="{PUBLIC}/commit/{release}"><code>{release[:12]}</code></a> · Proof <a href="{PUBLIC}/commit/{proof}"><code>{proof[:12]}</code></a> · Lean {esc(item['pins']['lean']['pin'].split(':')[-1])}</dd>
          </dl>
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
{preview("Verification · Project Lemma", "Compare the Lean statements, proof runs, negative controls, review and limitations of every published Project Lemma paper.", SITE + "verification/")}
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
    <p class="figures"><strong>{count}</strong> papers <span>·</span> <strong>{total:,}</strong> checked statements <span>·</span> <span class="reuse"><strong>{reused}</strong> editions reuse an earlier proof</span></p>
    <details class="key">
      <summary>How to read the evidence</summary>
      <p>Each row covers the latest edition. Several Lean statements can support one theorem. A clean build compiles the project sources and can reuse pinned libraries. A revised paper can reuse an unchanged proof.</p>
      <p>Lean + replay repeats the check with Lean’s own kernel. Palomar uses two independent kernels for selected comparisons. The linked source may adapt the proof. Preflight, verification and registration are separate stages.</p>
      <p>Negative controls test whether a check catches a changed statement, invalid input or damaged certificate.</p>
      <p>After minor edits, the JSON receipt identifies the earlier PDF the reviewers read.</p>
    </details>
  </header>
  <div class="filters" hidden>
    <label>Find a paper<input type="search" placeholder="Number, title or theorem" autocomplete="off" id="query"></label>
    <label>Show<select id="evidence">
      <option value="">All evidence</option>
      <option value="reused">Earlier proof revision</option>
      <option value="replay">Additional kernel checks</option>
      <option value="replayed">Lean replay</option>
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


def overview(item):
    """Project the same evidence as the row, including checks recorded after release."""
    e, extra = item["evidence"], item.get("supplement", {})
    reviews = list(e["review_kinds"])
    if "review" in extra and "external-ai" not in reviews:
        reviews.append("external-ai")
    return {"scope": e["scope"], "outside": e["outside"], "build_kind": e["build_kind"],
            "kernel_kind": e["kernel_kind"], "review_kinds": reviews,
            "controls_kind": "observed" if "controls" in extra else e["controls_kind"],
            "palomar": extra["palomar"]["status"] if "palomar" in extra else None}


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
                      "proof_revision": entry["proof_revision"], "statements": statement_count(entry),
                      **overview(entry)})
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
