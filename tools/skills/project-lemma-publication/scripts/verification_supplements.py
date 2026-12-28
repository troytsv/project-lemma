"""Attach public checks to the precise paper, proof and statement inventory they cover."""
from datetime import date, datetime, timezone
from hashlib import sha256
import re
import subprocess

from audit_release import PROJECT
from verification_material import _git

PUBLIC = f"https://github.com/{PROJECT}"
RUN = re.compile(re.escape(PUBLIC) + r"/actions/runs/[1-9]\d*(?:/attempts/[1-9]\d*)?", re.ASCII)
VERIFIED = re.compile(r"https://github\.com/PalomarRegistry/PalomarSubmission/actions/runs/[1-9]\d*", re.ASCII)
REGISTERED = re.compile(r"https://palomar-registry\.org/entry\.html\?id=PALOMAR-(\d{4}-\d\d-\d\d)-\d+&version=[1-9]\d*", re.ASCII)
DIGEST = re.compile("[0-9a-f]{64}")
REV = re.compile("[0-9a-f]{40}")
TAG = re.compile(r"[a-z0-9-]+-v\d+\.\d+\.\d+", re.ASCII)
TESTS = "tools/verification/statements-20261227"
TESTS_SHA256 = "b7c415cf82c06ab6863d65bca946b6df214260c5b02d2bbcd61b9c1eef41fd60"
BIND = {"tag", "release_commit", "proof_revision", "contract_sha256", "pdf_sha256", "archive_sha256"}


def require(ok, message):
    if not ok:
        raise ValueError(message)


def fields(obj, keys):
    require(isinstance(obj, dict) and set(obj) == set(keys.split()), f"Expected fields {keys}")


def day(s):
    require(isinstance(s, str) and date.fromisoformat(s).isoformat() == s, "Invalid date")
    require(s <= datetime.now(timezone.utc).date().isoformat(), "Date is in the future")
    return s


def evidence_link(url):
    match = REGISTERED.fullmatch(url)
    return bool(RUN.fullmatch(url) or match and day(match[1]))


def positive(n):
    return type(n) is int and n > 0


def binding(receipt):
    return dict(tag=receipt["tag"], release_commit=receipt["release_commit"],
                proof_revision=receipt["proof_revision"], contract_sha256=receipt["contracts"]["sha256"],
                pdf_sha256=receipt["pdf_sha256"], archive_sha256=receipt["archive"]["sha256"])


def paired(r, paper):
    fields(r, "model second_reader date pages reviewed_pdf_sha256 report_sha256 continuity")
    require(r["model"] == "Gemini 4 Neon (High)" and r["second_reader"] == "GPT-6.3 Astra",
            "Separate mathematical reviews required")
    day(r["date"])
    require(positive(r["pages"]) and DIGEST.fullmatch(r["report_sha256"])
            and DIGEST.fullmatch(r["reviewed_pdf_sha256"]), "Review identity missing")
    same = r["reviewed_pdf_sha256"] == paper["pdf_sha256"]
    require(r["continuity"] == ("same-pdf" if same else "checked-editorial-edits"),
            "Require review of the PDF or checked editorial continuity")
    return r


def compare(p, paper, safe_text):
    fields(p, "comparison_commit preflight preflight_sha256 status url basis proof_url targets "
              "source_tag source_commit summary")
    commit = p["comparison_commit"]
    require(REV.fullmatch(commit) and RUN.fullmatch(p["preflight"])
            and DIGEST.fullmatch(p["preflight_sha256"]), "Invalid comparison identity")
    route = "/".join(paper["contracts"]["path"].split("/")[:2])
    prefix = f"{PUBLIC}/blob/{commit}/{route}/"
    require(p["proof_url"].startswith(prefix) and re.fullmatch(
        r"(?:[a-zA-Z0-9_-]+/)+Solution\.lean", p["proof_url"][len(prefix):]), "Wrong solution link")
    require(p["basis"] in {"identical", "wrapped", "adapted"} and safe_text(p["summary"]),
            "Missing comparison scope")
    require(TAG.fullmatch(p["source_tag"]) and REV.fullmatch(p["source_commit"])
            and p["source_tag"].rsplit("-v", 1)[0] == paper["tag"].rsplit("-v", 1)[0],
            "Different source paper")
    if p["source_tag"] == paper["tag"]:
        require(p["source_commit"] == paper["release_commit"], "Mismatched source commit")
    state, url = p["status"], p["url"]
    require(state == "preflight" and url == p["preflight"]
            or state == "verified" and VERIFIED.fullmatch(url)
            or state == "registered" and REGISTERED.fullmatch(url), "Status and evidence disagree")
    if state == "registered":
        day(REGISTERED.fullmatch(url)[1])
    claims = {c["id"] for c in paper["contracts"]["claims"]}
    seen = set()
    targets = p["targets"]
    require(isinstance(targets, dict) and targets, "Missing compared targets")
    for name, target in targets.items():
        fields(target, "line related note" if "note" in target else "line related")
        ids = target["related"]
        require(re.fullmatch(r"[A-Za-z_][A-Za-z0-9_.']*", name) and positive(target["line"])
                and isinstance(ids, list) and ids and len(set(ids)) == len(ids)
                and set(ids) <= claims - seen and ("note" not in target or safe_text(target["note"])),
                "Wrong target or release labels")
        seen.update(ids)
    return {**p, "count": len(targets)}


def check_comparison_source(root, path, comparison, read):
    """A later edition can reuse a comparison, but cannot change its cited release."""
    tag = comparison["source_tag"]
    try:
        commit = _git(root, "rev-parse", "--verify", "--quiet", f"refs/tags/{tag}^{{commit}}").decode().strip()
    except subprocess.CalledProcessError as error:
        raise ValueError(f"Missing comparison source tag {tag}") from error
    require(commit == comparison["source_commit"], f"Mismatched comparison source commit for {tag}")
    for other in path.parent.glob("*.json"):
        if other == path:
            continue
        require(other.is_file() and not other.is_symlink(), "Invalid supplement path")
        prior = read(other).get("palomar")
        if prior is not None and prior["comparison_commit"] == comparison["comparison_commit"]:
            require((prior["source_tag"], prior["source_commit"]) == (tag, commit),
                    f"Conflicting comparison source in {other.name}")


def controls(root, evidence, paper, read):
    fields(evidence, "results_sha256 commit")
    folder = root / TESTS
    def digest(name):
        path = folder / name
        require(path.is_file() and not path.is_symlink(), "Missing statement control source")
        return sha256(path.read_bytes()).hexdigest()

    require(REV.fullmatch(evidence["commit"]) and digest("results.json") == evidence["results_sha256"] == TESTS_SHA256,
            "Statement control receipt mismatch")
    try:
        linked = _git(root, "cat-file", "blob", f"{evidence['commit']}:{TESTS}/results.json")
    except subprocess.CalledProcessError as error:
        raise ValueError("Missing statement control revision") from error
    require(sha256(linked).hexdigest() == TESTS_SHA256, "Linked statement record differs")
    data = read(folder / "results.json")
    require(type(data["schema"]) is int and data["schema"] == 2 and data["inputs_sha256"] == {
        k: digest(k) for k in ("check.py", "pins.json", "changes.json")}, "Control inputs differ")
    number = paper["number"]
    result = data["verified"][number]
    pin = read(folder / "pins.json")["papers"][number]
    require(pin["tag"] == result["tag"] and pin["proof"] == paper["proof_revision"]
            and pin["contracts_sha256"] == paper["contracts"]["sha256"]
            and not paper["contracts"].get("additional"), "Different tested edition or statement inventory")
    if paper["tag"] == pin["tag"]:
        require(pin["pdf_sha256"] == paper["pdf_sha256"]
                and pin["archive_sha256"] == paper["archive"]["sha256"], "Different tested release assets")
    expected = [(c["id"], c["theorem"]) for c in paper["contracts"]["claims"]]
    observed = [(c["id"], c["theorem"]) for b in result["batches"] for c in b["checks"]]
    count = result["changes_rejected"]
    require(result["proof_revision"] == paper["proof_revision"] and positive(count)
            and positive(result["original_matches"]) and result["original_matches"] == count
            and count == len(observed) == len(expected)
            and observed == expected and TAG.fullmatch(result["tag"])
            and result["tag"].rsplit("-v", 1)[0] == paper["tag"].rsplit("-v", 1)[0],
            "Control evidence for different claims")
    stamp = result["checked_utc"]
    require(re.fullmatch(r"\d{4}-\d\d-\d\dT\d\d:\d\d:\d\d(?:\.\d+)?(?:Z|\+00:00)", stamp, re.ASCII)
            and datetime.fromisoformat(stamp.replace("Z", "+00:00")) <= datetime.now(timezone.utc),
            "Invalid test timestamp")
    return {**evidence, "count": count, "tested_tag": result["tag"],
            "url": f"{PUBLIC}/tree/{evidence['commit']}/{TESTS}",
            "date": day(result["checked_utc"][:10]),
            "summary": "Lean matched each named proof to its statement and rejected one altered type per proof."}


def attach(root, paper, read, private):
    path = root / "editions/verification/supplements" / (paper["tag"] + ".json")
    if not path.exists():
        require("external-ai" not in paper["evidence"]["review_kinds"], "Missing paired review receipt")
        return
    require(path.is_file() and not path.is_symlink(), "Invalid supplement path")
    source = read(path)
    require(isinstance(source, dict) and BIND < source.keys()
            and source.keys() - BIND <= {"review", "controls", "palomar"}
            and {k: source[k] for k in BIND} == binding(paper), "Wrong release or proof")
    extra = {}
    try:
        if "review" in source:
            extra["review"] = paired(source["review"], paper)
        elif "external-ai" in paper["evidence"]["review_kinds"]:
            raise ValueError("A cross-model label needs both reviewers")
        if "controls" in source:
            extra["controls"] = controls(root, source["controls"], paper, read)
        if "palomar" in source:
            def safe(s):
                return isinstance(s, str) and s.strip() and not private.search(s)
            extra["palomar"] = compare(source["palomar"], paper, safe)
            check_comparison_source(root, path, extra["palomar"], read)
    except (KeyError, TypeError, AttributeError, ValueError) as error:
        raise ValueError(f"Invalid supplement for {paper['tag']}: {error}") from error
    paper["supplement"] = extra
