"""Compare reviewed Paper 002 v2.0.6 with the issued edition and supplemental evidence.

Stage the exact review delta and run digest. A reviewer checks the entire change,
including the two prose arguments outside theorem environments, before setting
REVIEWED_TEX and the batch digest in BATCH. Neither digest proves equivalence.
"""

import argparse
from hashlib import sha256
import json
import os
from pathlib import Path
import re
import subprocess
import sys
from tempfile import TemporaryDirectory

sys.path.insert(0, str(Path(__file__).resolve().parent))
from verify_series import TOOLS, UPSTREAM, fingerprint, git, require, selected, tree

sys.path.insert(0, str(Path(TOOLS).resolve()))
from referee_statements import check_statement
import check_edition as edition


BATCH = ("42204faa594ffd239a72f9154f315819bfca62a3", ("002",), "8a8bafa7ed725d64e009ca27c3eb6b5e2cdb2718bdb0271b4e366eb98f651647")
BASE, PAPERS, REVIEWED = BATCH
REVIEWED_TEX = "5f6403fd1bd8f07cf85963eac88c913f1d42134c33693cbbba6e83774e086e27"
BRANCH = "release/review-002-final-20261228"
ISSUED = "670ebdf10376e22266a32546b6b6a3bfb0e2325f"
PROOF = "b2a7095513f6a0a539264e7745b04f254dc306a2"
PRIOR = "cover-40-12-2-v2.0.5"
TAG = "cover-40-12-2-v2.0.6"
PROOF_TAG = "cover-40-12-2-v2.0.0"
VERSION = "2.0.6"
RELEASE_DATE = "28 December 2026"
FOLDER = "problems/002-cover-40-12-2/"
GATE = "tools/verify_review.py"
WORKFLOW = ".github/workflows/review-editions.yml"
SERIES = "editions/series.json"
RECEIPT = FOLDER + "hosted-exact-source-receipt.json"
STATEMENT = "docs/papers/002/Statement.lean"
TEX = FOLDER + "paper/paper.tex"
PDF = FOLDER + "paper/paper.pdf"
EDITABLE = {TEX, PDF, FOLDER + "CITATION.cff", FOLDER + "README.md", FOLDER + "PUBLICATION.md"}
ALLOWED = EDITABLE | {GATE, WORKFLOW, SERIES, "README.md", "problems/README.md", "editions/README.md"}
SUPPLEMENT = "https://github.com/troytsv/project-lemma/actions/runs/46665682010"


def unique(pairs):
    require(len(dict(pairs)) == len(pairs), "Duplicate JSON key")
    return dict(pairs)


def read(rev, name):
    return json.loads(git("show", rev + ":" + name), object_pairs_hook=unique)


def normalized_gate(raw):
    # Bind changes to this checker too. Only filling the two review pins is neutral.
    for prefix, suffix in ((f'BATCH = ("{BASE}", ("002",), "', '")'), ('REVIEWED_TEX = "', '"')):
        pattern = rb"(?m)^" + re.escape(prefix.encode()) + rb"(?:PENDING|[0-9a-f]{64})" + re.escape(suffix.encode()) + rb"$"
        raw, count = re.subn(pattern, (prefix + "PENDING" + suffix).encode(), raw)
        require(count == 1, "Ambiguous review pin")
    return sha256(raw).hexdigest()


def delta(staged):
    require(re.fullmatch("[0-9a-f]{40}", BASE), "Supply the full reviewed base commit")
    args = ["diff", "--no-renames", "--raw", "--no-abbrev", "-z", BASE]
    parts = git(*args, "--cached" if staged else "HEAD").split(b"\0")[:-1]
    changes = {}
    for raw, name in zip(parts[::2], parts[1::2], strict=True):
        _, mode, _, oid, status = raw.decode().split()
        require(mode == "100644" and status in ("A", "M"), f"Unexpected mode or removal: {name}")
        changes[name.decode()] = oid
    require(GATE in changes and WORKFLOW in changes, "Include the checker and named workflow")
    gate = git("cat-file", "blob", changes[GATE])
    require(gate == Path(__file__).read_bytes(), "Use the exact staged or committed checker")
    changes[GATE] = normalized_gate(gate)
    return changes


def file(name, rev="HEAD"):
    return git("show", rev + ":" + FOLDER + name)


def scope(changes, staged=False):
    require(PAPERS == ("002",) and EDITABLE | {GATE, SERIES, WORKFLOW} <= changes.keys() <= ALLOWED,
            f"Unexpected or missing files: {sorted(changes.keys() - ALLOWED)}, "
            f"{sorted((EDITABLE | {GATE, SERIES, WORKFLOW}) - changes.keys())}")
    old = git("show", BASE + ":" + WORKFLOW)
    ref = "" if staged else "HEAD"
    trigger = b"branches: [release/review-related-20261228]"
    require(old.count(trigger) == 1 and old.replace(trigger, f"branches: [{BRANCH}]".encode())
            == git("show", ref + ":" + WORKFLOW), "Unexpected workflow or branch")


def edition_row():
    for tag, rev in ((PRIOR, ISSUED), (PROOF_TAG, PROOF)):
        require(git("rev-parse", f"refs/tags/{tag}^{{commit}}").decode().strip() == rev, f"{tag} moved")
    old, new = read(BASE, SERIES), read("HEAD", SERIES)
    info = read(BASE, "docs/catalogue.json")["papers"]["002"]
    row = old[PRIOR]
    require((info["tag"], info["release_commit"]) == (PRIOR, ISSUED)
            and row == read(ISSUED, SERIES)[PRIOR] and row["number"] == "002"
            and row["folder"] + "/" == FOLDER and row["version"] == "2.0.5"
            and row["proof_revision"] == PROOF and row["primary_url"] == SUPPLEMENT
            and row["inventory"] == FOLDER + "formal/theorem-contracts.json"
            and (row["title"], row["version"], row["pdf_sha256"], PROOF, row["proof_url"], SUPPLEMENT)
            == tuple(info[k] for k in ("title", "version", "pdf_sha256", "proof_revision", "proof", "verification"))
            and sha256(file("paper/paper.pdf", ISSUED)).hexdigest() == row["pdf_sha256"],
            "Wrong predecessor or supplemental proof reference")
    require(TAG not in old and TAG in new, f"Expected a new row for {TAG}")
    pages = new[TAG]["pages"]
    pdf = file("paper/paper.pdf")
    digest = sha256(pdf).hexdigest()
    require(type(pages) is int and pages > 0 and pdf.startswith(b"%PDF-")
            and digest != row["pdf_sha256"], f"Check new PDF for {TAG}")
    old[TAG] = dict(row, predecessor=PRIOR, version=VERSION, pdf_sha256=digest, pages=pages)
    require(fingerprint(new) == fingerprint(old), "Series history, scope or proof reference changed")
    return old[TAG]


def compare_inputs(row, original, prior, base, current):
    # Keep the original comparison of all executable sources and certificates.
    inputs = selected(original, "002", row)
    require(len(inputs) == 605 and sum(p.endswith(".lean") for p in inputs) == 385
            and all(selected(files, "002", row) == inputs for files in (prior, base, current)),
            "Changed proof inputs")
    # Include every file under the workflow roots, even Markdown and receipts.
    roots = (FOLDER, UPSTREAM, ".github/actions/problem002-lean/")

    def complete(files):
        return {p: v for p, v in files.items() if p not in EDITABLE and (p.startswith(roots) or p in inputs)}

    first, previous = complete(original), complete(prior)
    # The issued tag already had 22 revised Markdown notes and 3 new receipts.
    # Pin both sides of precisely those historical edits. No further exceptions.
    history = {p: [first.get(p), previous.get(p)] for p in first.keys() | previous.keys()
               if first.get(p) != previous.get(p)}
    require(len(history) == 25 and fingerprint(history) ==
            "86496e956c76149fa7f95c3333803c735a4b00d205a2766f26a88adaffb6b112",
            "Unknown historical change between the proof and the issued tag")
    require(len(previous) == 669 and previous == complete(base) == complete(current),
            "Changed companion, numerical input or receipt")
    extras = {STATEMENT, "docs/papers/002/proof-map.tex", "docs/papers/002/proof-map.pdf",
              ".gitattributes", "tools/package_release.py", "tools/archive-scope.json", TOOLS + "audit_release.py"}
    for path in extras:
        require(prior[path] == base.get(path) == current.get(path), path)
    require({p for p in current if p.startswith(FOLDER + "paper/")} == {TEX, PDF}
            and all(current[p].startswith("100644:") for p in EDITABLE),
            "Paper 002 has one TeX source, one PDF and an inline bibliography")


def supplement(raw, inventory, gate):
    data = json.loads(raw, object_pairs_hook=unique)
    failed, verified = data["original_named_workflow"], data["supplemental_workflow"]
    require((data["status"], data["release_tag"], data["release_revision"]) == ("verified", PROOF_TAG, PROOF)
            and (failed["run_id"], failed["conclusion"], failed["head_sha"]) == (46578930653, "failure", PROOF)
            and (verified["run_id"], verified["conclusion"], verified["audited_contracts"])
            == (46665682010, "success", 42)
            and verified["workflow_head"] == "fa6ee2d1dbdfb22e9fec5d6a9b4caffe6acfdb07"
            and verified["job_ids"]["Clean Lean build and end-to-end theorem gate"] == 143107991080,
            "Wrong supplemental evidence")
    require(verified["hashed_gate_inputs"] == {"theorem-contracts.json": sha256(inventory).hexdigest(),
                                              "formal_gate.py": sha256(gate).hexdigest()},
            "Supplemental contract or gate hash")
    require(sha256(raw).hexdigest() == "382ac7357bb92f755ce1ee0817340e00c87335f79abe1d602e6d3b8af5691480",
            "Changed supplemental record")


def proof(row):
    compare_inputs(row, tree(PROOF), tree(ISSUED), tree(BASE), tree("HEAD"))
    raw = git("show", "HEAD:" + row["inventory"])
    supplement(git("show", "HEAD:" + RECEIPT), raw, git("show", "HEAD:" + TOOLS + "formal_gate.py"))
    require(sha256(raw).hexdigest() == row["inventory_sha256"] and raw == Path(row["inventory"]).read_bytes(),
            "Wrong checkout or inventory")
    statement, _, claims = check_statement(Path(row["folder"]))
    require(statement == Path(STATEMENT) and statement.read_bytes() == git("show", "HEAD:" + STATEMENT)
            and claims == json.loads(raw, object_pairs_hook=unique)["claims"]
            and len(claims) == row["contracts"] == 42, "Referee statements")
    print(TAG, "605 proof inputs and all 42 named contracts match", PROOF)
    print("Original run 46578930653 failed. Earlier supplemental check of these statements and dependencies:",
          SUPPLEMENT)


FILE_COMMAND = re.compile(
    r"\\(?:input|@{1,2}input|include|includeonly|includegraphics|import|subfile|verbatiminput|"
    r"lstinputlisting|InputIfFileExists|openin|addbibresource|bibliography(?:style)?)"
    r"(?![a-zA-Z@])(?:\{[^{}]*\})?")
IMPORTS = re.compile(r"\\csname.*?\\endcsname|\\(?:documentclass|usepackage|RequirePackage|IfFileExists)"
                     r"\s*(?:\[[^]]*\]\s*)?\{[^{}]*\}", re.S)
ENV = "abstract|theorem|lemma|corollary|proposition|definition|example|equation|thebibliography"
CLAIMS = re.compile(r"\\begin\{(" + ENV + r")\}(.*?)\\end\{\1\}", re.S)
BOUNDARY = re.compile(r"\\(?:begin|end)\s*\{\s*(?:" + ENV + r")\s*\*?\s*\}")
KINDS = ["abstract", "theorem", "theorem", "theorem", "equation", "theorem", "thebibliography"]
LABELS = re.compile(r"\\(?:label|datatitle|figtitle)\{[^{}]*\}")
CONTROL = re.compile(r"\\(?:if[a-zA-Z@]*|else|fi|csname|[egx]?def|let|catcode|newtheorem|"
                     r"(?:new|renew|provide)(?:command|environment))\b")


def protected(tex):
    active = re.sub(r"(?<!\\)%[^\n]*", "", tex)
    require(not FILE_COMMAND.search(active), "Unexpected file command in self-contained TeX")
    require(active.count(r"\begin{document}") == active.count(r"\end{document}") == 1,
            "Document boundary")
    claims = CLAIMS.findall(tex)
    body = edition.manuscript_body(tex)
    require([kind for kind, text in claims] == KINDS
            and CLAIMS.findall(active) == claims == CLAIMS.findall(body)
            and len(BOUNDARY.findall(active)) == 2 * len(claims), "Changed TeX boundaries")
    definitions = re.findall(r"(?m)^\\newtheorem.*$", active)
    return claims, IMPORTS.findall(active), CONTROL.findall(active), LABELS.findall(active), definitions


def sources(tex, prior):
    require(protected(tex) == protected(prior), "Changed protected statement, bibliography, label or command")
    require(re.findall(r"(?m)^\\date\{(.+?)\}$", tex) == [RELEASE_DATE], "Release date")
    require(edition.release_url(TAG, VERSION) in edition.manuscript_body(tex)
            and edition.release_url(PRIOR, "2.0.5") not in edition.manuscript_body(tex), "TeX release URL")
    header = edition.series_source(tex, "002", VERSION, TAG)
    edition.presentation_source(tex)
    return header


def records():
    url = edition.release_url(TAG, VERSION)
    cff = file("CITATION.cff", ISSUED).decode().replace(PRIOR, TAG)
    cff = cff.replace('version: "2.0.5"', 'version: "2.0.6"')
    cff = cff.replace('date-released: "2026-12-21"', 'date-released: "2026-12-28"')
    require(cff.encode() == file("CITATION.cff") and cff.count(url) == 1, "Citation mismatch")
    first = re.search(r"\[([^\]\n]+)\]\(" + re.escape(edition.RELEASES) + r"([^)\n]+)\)",
                      file("README.md").decode())
    require(first and first[2] == TAG and re.findall(r"\d+\.\d+\.\d+", first[1]) == [VERSION],
            "README release link or version label")
    record = file("PUBLICATION.md").decode()
    heading, _, history = file("PUBLICATION.md", ISSUED).decode().partition("\n\n")
    start = f"{heading}\n\n## Version {VERSION} · {RELEASE_DATE}\n\n"
    added = record[len(start):-len(history)]
    archive = url.removesuffix("tag/" + TAG) + f"download/{TAG}/{TAG}"
    links = (archive + ".pdf", archive + "-sources.zip", edition.RELEASES + PRIOR)
    require(record.startswith(start) and history and record.endswith("\n\n" + history)
            and "\n## Version " not in added and all(f"]({link})" in added for link in links),
            "Publication history")
    return url


def check_recorder(work, expected, tag):
    recorded = (work / "paper.fls").read_text(encoding="utf-8").splitlines()
    used = {(work / line[6:]).resolve() for line in recorded
            if line.startswith("INPUT ") and line.lower().endswith((".tex", ".bbl", ".bib"))}
    require(used == expected, f"{tag} unexpected TeX inputs: {used ^ expected}")


def manuscript(row, tex, header, url):
    raw = file("paper/paper.pdf")
    pages, metadata = edition.extract(raw)
    issues = (edition.inspect(pages, metadata, VERSION) + edition.series_pdf(raw, header)
              + edition.presentation_pdf(pages, url) + edition.compact_pdf(pages, edition.pdf_uris(raw), url))
    require(len(pages) == row["pages"] and metadata["Title"] == row["title"] and not issues,
            f"{TAG} PDF title, page count or layout: {issues}")
    with TemporaryDirectory() as tmp:
        work = Path(tmp).resolve()
        source = work / "paper.tex"
        source.write_bytes(tex.encode())
        require(CLAIMS.findall(edition.manuscript_body(tex, work)) == CLAIMS.findall(tex),
                "Statement expansion")
        # The references are inside paper.tex. There is no BibTeX pass.
        latex = ["pdflatex", "-recorder", "-no-shell-escape", "-halt-on-error", "-interaction=nonstopmode", "paper"]
        for _ in range(4):
            run = subprocess.run(latex, cwd=work, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
            require(not run.returncode, f"{TAG} {run.stdout[-2000:].decode(errors='replace')}")
            check_recorder(work, {source}, TAG)
        log = (work / "paper.log").read_text(errors="replace")
        errors = re.findall(r"(?im)^.*(?:overfull \\[hv]box|undefined (?:references|citations)|missing character|"
                            r"(?:Citation|Reference) .* undefined|Warning--|labels may have changed).*$", log)
        rebuilt = (work / "paper.pdf").read_bytes()
        require(not errors and url in edition.pdf_uris(rebuilt), f"{TAG} rebuild or release link: {errors}")
    print(TAG, row["pdf_sha256"], "committed PDF checked, sources rebuilt separately")


def check_pins(digest, tex):
    require(all(re.fullmatch("[0-9a-f]{64}", s) for s in (REVIEWED, REVIEWED_TEX)),
            "Review pending. Inspect the complete staged delta and the revised mathematical prose")
    require(sha256(tex).hexdigest() == REVIEWED_TEX, "TeX differs from the reviewed text")
    require(digest == REVIEWED, f"Review changes before accepting {digest}")


def main(stage):
    staged = stage == "digest"
    if not staged:
        require("PENDING" not in (REVIEWED, REVIEWED_TEX), "Review pending. No edition accepted")
    changes = delta(staged)
    scope(changes, staged)
    digest = fingerprint([BASE, PAPERS, changes])
    if staged:
        tex = git("show", ":" + TEX)
        sources(tex.decode(), file("paper/paper.tex", ISSUED).decode())
        print("Staged inputs only. Check the full diff before setting either pin.")
        print(*sorted(changes), "REVIEWED_TEX " + sha256(tex).hexdigest(), digest, sep="\n")
        return
    head = git("rev-parse", "HEAD").decode().strip()
    require(head == os.environ.get("GITHUB_SHA", head), "Wrong checkout")
    if os.environ.get("GITHUB_ACTIONS") == "true":
        require(os.environ.get("GITHUB_REF") == "refs/heads/" + BRANCH, "Wrong review branch")
    require(git("merge-base", BASE, head).decode().strip() == BASE, "Wrong base")
    raw = file("paper/paper.tex")
    check_pins(digest, raw)
    row = edition_row()
    tex = raw.decode()
    header = sources(tex, file("paper/paper.tex", ISSUED).decode())
    url = records()
    if stage == "proof":
        proof(row)
    else:
        manuscript(row, tex, header, url)
    print(f"PASS {stage} at {head}. No Lean replay.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("stage", choices=("digest", "proof", "manuscripts"))
    main(parser.parse_args().stage)
