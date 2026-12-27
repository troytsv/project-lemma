"""Extract the inputs to a recorded proof check from local release and proof commits.

The caller supplies the catalogue row, its number and the published source ZIP
metadata. The release audit checks ZIP contents separately. Inventory extraction
does not run Lean or establish a verification outcome.
"""
from hashlib import sha256
from io import BytesIO
import json
import os
from pathlib import Path
import re
import subprocess

from audit_release import PIN_ONLY_PROBLEMS, PROBLEM_001_FORMAL, PROBLEM_002, PROJECT, check
from catalogue_check import SITE
from formal_gate import read_contracts
from referee_statements import contract_inventory

PUBLIC = "https://github.com/" + PROJECT
REVISION = re.compile("[0-9a-f]{40}")
SERIES = "editions/series.json"


def _json(raw):
    def distinct(pairs):
        fields = dict(pairs)
        check(len(fields) == len(pairs), "Duplicate JSON key in release inputs")
        return fields

    return json.loads(raw, object_pairs_hook=distinct)


class _Inventory:
    """Let the publication checker read the tagged bytes with their original path."""

    def __init__(self, path, data):
        self.path, self.data = path, data

    def resolve(self):
        return Path(self.path)

    def read_text(self, encoding):
        return self.data.decode(encoding)


def _git(root, *args, input=None):
    env = dict(os.environ, GIT_NO_LAZY_FETCH="1", GIT_ALLOW_PROTOCOL="")
    return subprocess.check_output(["git", "--no-replace-objects", "-C", root, *args],
                                   env=env, input=input)


def _blobs(root, tag, commit, proof, files, shared, lake):
    """Read the selected blobs in one batch, including both copies on proof reuse."""
    wanted = [(commit, path) for path in files + shared]
    if proof != commit:
        wanted.extend((proof, path) for path in shared)
    requests = [f"refs/tags/{tag}^{{commit}}"] + [f"{rev}:{path}" for rev, path in wanted]
    data = _git(root, "cat-file", "--batch", input=("\n".join(requests) + "\n").encode())
    stream = BytesIO(data)
    result = {}
    for request in requests:
        header = stream.readline().split()
        rev, _, path = request.partition(":")
        if header == [request.encode(), b"missing"] and path == lake:
            # A missing object in a partial clone is not evidence of an absent manifest.
            listed = _git(root, "ls-tree", rev, "--", path)
            check(not listed, f"Missing Git object for {request}")
            raw = None
        else:
            check(len(header) == 3, f"Missing tagged input {request}")
            oid, kind, size = header
            raw = stream.read(int(size))
            check(len(raw) == int(size) and stream.read(1) == b"\n", f"Truncated input {request}")
            if not path:
                check(kind == b"commit" and oid.decode() == commit, f"Release commit differs for {tag}")
                continue
            check(kind == b"blob", f"Expected a file at {request}")
        if rev != commit:
            check(result[path] == raw, f"Proof and edition differ for {tag} at {path}")
        else:
            result[path] = raw
    check(not stream.read(1), f"Unexpected Git response for {tag}")
    return result


def _pins(files, tool, lake, guide):
    pin = files[tool].decode().strip()
    check(re.fullmatch(r"leanprover/lean4:v[0-9]+\.[0-9]+\.[0-9]+(?:-rc[0-9]+)?", pin),
          f"Invalid Lean version in {tool}")
    pins = {"lean": {"pin": pin, "path": tool, "sha256": sha256(files[tool]).hexdigest()}}
    if guide:
        text = files[guide].decode()
        check("Problem 001" in text or PROBLEM_001_FORMAL in text, f"Missing shared pin in {guide}")
        pins["shared_pin_guide"] = guide
    if files[lake] is None:
        pins["mathlib"] = {"revision": None, "reason": "No Lake manifest at " + lake}
    else:
        packages = [p for p in _json(files[lake])["packages"] if p["name"] == "mathlib"]
        check(len(packages) == 1, f"Expected one Mathlib package in {lake}")
        pkg = packages[0]
        check(REVISION.fullmatch(pkg["rev"]) and re.fullmatch(r"https://[^/\s]+/\S+", pkg["url"])
              and isinstance(pkg["inputRev"], str) and pkg["inputRev"].strip(),
              f"Invalid Mathlib revision in {lake}")
        pins["mathlib"] = {"path": lake, "sha256": sha256(files[lake]).hexdigest(),
                           "revision": pkg["rev"], "input": pkg["inputRev"], "url": pkg["url"]}
    return pins


def _auxiliary(files, prefix, paths, proof, primary):
    """Only count positive inventories pinned by the proof driver and its gate reports."""
    book = _json(files[prefix + "proof-map.json"])
    result = []
    seen = {claim["theorem"] for claim in primary}
    ids = {claim["id"] for claim in primary}
    for path in paths:
        group = path.split("/")[-2]
        data = files[path]
        digest = sha256(data).hexdigest()
        check(book["files"][path.removeprefix(prefix)] == digest, f"Unpinned inventory {path}")
        _json(data)
        imports, claims = read_contracts(_Inventory(path, data))
        gate = book["checks"][group]
        names = {claim["theorem"] for claim in claims}
        check(gate["imports"] == imports and names <= gate["programs"]["Gate"]["reports"].keys(),
              f"Inventory differs from the gate for {path}")
        check(seen.isdisjoint(names), f"Repeated target in {path}")
        check(ids.isdisjoint(row["id"] for row in claims), f"Repeated claim ID in {path}")
        seen.update(names)
        ids.update(row["id"] for row in claims)
        result.append({"path": path, "sha256": digest, "claims": claims,
                       "url": f"{PUBLIC}/blob/{proof}/{path}"})
    return result


def material(root: Path, paper: dict) -> dict:
    """Return the published evidence for one numbered catalogue row with ZIP metadata."""
    try:
        return _material(root, paper)
    except (KeyError, AttributeError, TypeError, OSError, subprocess.CalledProcessError) as error:
        raise ValueError(f"Missing or invalid release input: {error}") from error


def _material(root, paper):
    number, tag, version = paper["number"], paper["tag"], paper["version"]
    commit, proof = paper["release_commit"], paper["proof_revision"]
    match = re.fullmatch(r"([a-z0-9]+(?:-[a-z0-9]+)*)-v([0-9]+\.[0-9]+\.[0-9]+)", tag)
    check(match and match[2] == version and re.fullmatch("[0-9]{3,}", number)
          and REVISION.fullmatch(commit) and REVISION.fullmatch(proof), "Invalid edition identity")
    slug = "mills-number-14" if match[1] == "mills-14" else match[1]
    folder = f"problems/{number}-{slug}"
    article = f"{SITE}papers/{number}/"
    download = f"{PUBLIC}/releases/download/{tag}/{tag}"
    archive = paper["archive"]
    check(set(archive) == {"url", "bytes", "sha256"} and archive["url"] == download + "-sources.zip"
          and type(archive["bytes"]) is int and archive["bytes"] > 0
          and re.fullmatch("[0-9a-f]{64}", archive["sha256"]), f"Invalid source ZIP for {tag}")

    inventory = contract_inventory(Path(folder)).as_posix()
    pdf, citation = folder + "/paper/paper.pdf", folder + "/CITATION.cff"
    shared = (folder == PROBLEM_002 or folder in PIN_ONLY_PROBLEMS) and not _git(
        root, "ls-tree", commit, "--", folder + "/formal/lean-toolchain")
    guide = folder + "/formal/VERIFICATION.md" if shared else None
    base = PROBLEM_001_FORMAL if shared else folder + "/formal/"
    tool, lake = base + "lean-toolchain", base + "lake-manifest.json"
    prefix = folder + "/formal/"
    checks = _git(root, "ls-tree", "-r", "--name-only", proof, "--", prefix + "checks/")
    extra = [s for s in checks.decode().splitlines()
             if re.fullmatch(re.escape(prefix) + r"checks/[\w-]+/spec\.json", s)]
    files_needed = [prefix + "proof-map.json", *extra] if extra else []
    files = _blobs(root, tag, commit, proof, [SERIES, pdf, citation] + ([guide] if guide else []),
                   [inventory, tool, lake, *files_needed], lake)
    fingerprint = sha256(files[inventory]).hexdigest()
    _json(files[inventory])  # Reject duplicate fields before the formal checker's JSON reader.
    _, claims = read_contracts(_Inventory(inventory, files[inventory]))
    check(sha256(files[pdf]).hexdigest() == paper["pdf_sha256"], f"Tagged PDF differs for {tag}")
    for key in ("title", "version"):
        values = re.findall(rf"^{key}:[ \t]*([^\r\n]+)", files[citation].decode(), re.M)
        check(len(values) == 1 and values[0].strip().strip("\"'") == paper[key],
              f"Tagged {key} differs for {tag}")

    edition = _json(files[SERIES]).get(tag)
    check(edition == _json((root / SERIES).read_bytes()).get(tag), f"Changed series record for {tag}")
    if edition is not None:
        expected = {"number": number, "folder": folder, "version": version, "title": paper["title"],
                    "pdf_sha256": paper["pdf_sha256"], "inventory": inventory,
                    "inventory_sha256": fingerprint, "contracts": len(claims), "proof_revision": proof,
                    "primary_url": paper["verification"], "proof_url": paper["proof"]}
        check(all(edition[k] == v for k, v in expected.items()), f"Series mismatch for {tag}")
    else:
        check(proof == commit, f"Undocumented proof reuse for {tag}")
    statement = (article + "Statement.lean" if folder == PROBLEM_002 else
                 f"{PUBLIC}/blob/{tag if edition else commit}/{folder}/Statement.lean")
    links = {"article": article, "release": f"{PUBLIC}/releases/tag/{tag}", "pdf": download + ".pdf",
             "statement": statement, "proof": f"{PUBLIC}/tree/{proof if edition else tag}/{folder}/formal",
             "verification": paper["verification"]}
    check(all(paper[k] == url for k, url in links.items()) and re.fullmatch(
        re.escape(PUBLIC) + r"/actions/runs/[1-9][0-9]*(?:/attempts/[1-9][0-9]*)?", links["verification"]),
        f"Invalid catalogue links for {tag}")
    contracts = {"path": inventory, "sha256": fingerprint, "claims": claims,
                 "url": f"{PUBLIC}/blob/{proof}/{inventory}"}
    if extra:
        contracts["additional"] = _auxiliary(files, prefix, extra, proof, claims)
    return {"tag": tag, "title": paper["title"], "release_commit": commit, "proof_revision": proof,
            "links": links, "pdf_sha256": paper["pdf_sha256"], "pins": _pins(files, tool, lake, guide),
            "archive": dict(archive), "contracts": contracts}
