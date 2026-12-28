"""Public proof references, published test inputs and explicitly recorded results.

A run link identifies a check. A test file lists inputs. Neither supplies a verdict.
"""
from hashlib import sha256
from io import BytesIO
import json
import os
from pathlib import Path
import re
import subprocess

from audit_release import PROJECT, check as _require
from referee_statements import contract_inventory

PUBLIC = "https://github.com/" + PROJECT
CONTROL_FILES = (
    "negative-controls", "spectrum-mutations", "changed-types", "alterations",
    "audit/entry-controls", "assignment-edits", "median-edits", "track-edits",
)
SUPPLEMENT_002 = "382ac7357bb92f755ce1ee0817340e00c87335f79abe1d602e6d3b8af5691480"


def _fields(pairs):
    obj = dict(pairs)
    _require(len(pairs) == len(obj), "Duplicate key in verification evidence")
    return obj


def _reference(revision, path, raw):
    return {"url": f"{PUBLIC}/blob/{revision}/{path}", "sha256": sha256(raw).hexdigest()}


def _read(root, tag, commit, paths):
    """Use one local Git process per article, with no cache of mutable tags or HEAD."""
    ref = f"refs/tags/{tag}^{{commit}}"
    requests = list(dict.fromkeys([ref, *paths]))
    response = subprocess.check_output(
        ["git", "--no-replace-objects", "-C", root, "cat-file", "--batch"],
        input="".join(key + "\n" for key in requests).encode(),
        env=dict(os.environ, GIT_NO_LAZY_FETCH="1", GIT_ALLOW_PROTOCOL=""),
    )
    stream = BytesIO(response)
    files = {}
    for key in requests:
        header = stream.readline().decode("ascii").rstrip("\n")
        if header == key + " missing":
            _require(key != ref, f"Missing release tag {tag}")
            continue
        oid, kind, size = header.split()
        if key == ref:
            _require(kind == "commit" and oid == commit, f"Different release commit for {tag}")
        else:
            _require(kind == "blob", f"Expected a file at {key}")
        files[key] = stream.read(int(size))
        _require(stream.read(1) == b"\n", f"Incomplete Git object at {key}")
    _require(not stream.read(1), f"Unexpected Git response for {tag}")
    return files


def _test_input(name, data, claims):
    """Match variant inventories to their declared IDs or theorem names, without executing edits."""
    ids = {c["id"] for c in claims}
    if name == "audit/entry-controls":
        return "entry-point edits", sum(len(x["changes"]) for x in data.values())
    if name == "negative-controls":
        _require({key for key, old, new in data} <= ids, "Unknown negative control ID")
        return "edits by contract ID", len(data)
    if isinstance(data, list) or "claims" in data:
        rows = data if isinstance(data, list) else data["claims"]
        _require({row["theorem"] for row in rows} <= {c["theorem"] for c in claims},
                 "Unknown theorem in variants")
        return "variants by theorem name", len(rows)
    _require(data.keys() <= ids, f"Unknown contract in {name}")
    if name == "spectrum-mutations":
        _require(all(isinstance(v, list) and all(isinstance(s, str) for s in v) for v in data.values()),
                 "Unknown spectrum variants")
        return "variants by contract ID", sum(map(len, data.values()))
    if all(isinstance(v, str) for v in data.values()):
        return "variants by contract ID", len(data)
    _require(all(isinstance(v, list) and len(v) == 2 for v in data.values()), f"Unknown edits in {name}")
    return "edits by contract ID", len(data)


def _supplement(raw, ref, proof, inventory, count):
    # The supplemental workflow ran at a different revision from its checkout of the proof.
    _require(sha256(raw).hexdigest() == ref["sha256"] == SUPPLEMENT_002, "Different 002 supplemental receipt")
    record = json.loads(raw)
    job = record["supplemental_workflow"]
    _require(record["status"] == "verified" and job["conclusion"] == "success"
             and record["release_revision"] == record["published_release"]["git"] == proof
             and job["run_id"] == 46665682010 and job["audited_contracts"] == count
             and job["hashed_gate_inputs"]["theorem-contracts.json"] == inventory,
             "Different 002 proof or contract inventory")
    return dict(ref, proof_tag=record["release_tag"], proof_revision=proof,
                supplemental={k: job[k] for k in ("run_id", "workflow_head", "conclusion",
                                                   "audited_contracts", "job_ids", "gate_log_sha256")})


def _data_replay(replay, manifest):
    record, ref = replay
    entries, src = manifest
    _require(record["manifest_sha256"] == src["sha256"], "Different replay manifest")
    for case, entry in zip(record["cases"], entries, strict=True):
        _require(case["sha256"] == entry["raw_sha256"] and case["entries"] == entry["ideal_states"]
                 and all(case[k] == entry[k] for k in ("a", "k", "winning_opening", "repeat",
                                                       "minimax_transitions")), "Different replay case")
    return dict(ref, manifest=src, cases=len(entries),
                negative_controls=[{k: c[k] for k in ("control", "status")} for c in record["negative_controls"]])


def _action(root, folder, version):
    # The action can be published alongside the site. Its raw hash keeps this link stable
    # across that commit. Never include the free-text evidence field.
    key = f"v{version}.github.release"
    paths = [f"editions/receipts/{folder}/{key}/outcome.json",
             f"problems/{folder}/publication-actions/{key}/outcome.json"]
    found = [path for path in paths if (root / path).is_file()]
    _require(len(found) == 1, f"Missing or ambiguous release action for {folder} {version}")
    path, = found
    raw = (root / path).read_bytes()
    _require(b"\r\n" not in raw, f"Use LF line endings before hashing {path} for publication")
    action = json.loads(raw, object_pairs_hook=_fields)
    _require(action["key"] == key and action["outcome"] == "confirmed"
             and re.fullmatch(r"[0-9T:.+-]+Z?", action["utc"]), f"Different release action at {path}")
    return dict(_reference("main", path, raw), key=key, outcome=action["outcome"], utc=action["utc"])


def checks(root: Path, number: str, tag: str, proof: str, commit: str, *, proof_link=None) -> dict:
    """Extract evidence for this tag. Supply the validated catalogue link during site generation."""
    match = re.fullmatch(r"([a-z0-9]+(?:-[a-z0-9]+)*)-v([0-9]+\.[0-9]+\.[0-9]+)", tag)
    _require(match and re.fullmatch(r"[0-9]{3,}", number)
             and all(re.fullmatch(r"[a-f0-9]{40}", rev) for rev in (commit, proof)), "Invalid edition identity")
    slug, version = match.groups()
    folder = number + "-" + ("mills-number-14" if slug == "mills-14" else slug)
    base = f"problems/{folder}/"
    inventory = contract_inventory(Path(base)).as_posix()
    controls = {name: base + "formal/" + name + ".json" for name in CONTROL_FILES}
    paired = [inventory, *controls.values()]
    if number == "005":
        paired += [base + "data/independent-replay.json", base + "data/manifest.json"]
    supplement = base + "hosted-exact-source-receipt.json"
    files = _read(root, tag, commit, [f"{commit}:editions/series.json", "HEAD:docs/catalogue.json",
                                      f"{commit}:{supplement}",
                                      *(f"{rev}:{path}" for rev in (commit, proof) for path in paired)])
    for path in paired:
        _require(files.get(f"{commit}:{path}") == files.get(f"{proof}:{path}"),
                 f"Proof inputs differ for {tag} at {path}")
    _require(f"{commit}:{inventory}" in files, f"Missing inventory for {tag} at {inventory}")
    raw = files[f"{commit}:{inventory}"]
    claims = json.loads(raw, object_pairs_hook=_fields)["claims"]
    digest = sha256(raw).hexdigest()
    series = json.loads(files.get(f"{commit}:editions/series.json", b"{}"), object_pairs_hook=_fields).get(tag)
    row = {"tag": tag, "proof_workflow_result": None, "test_inputs": []}
    if series:
        _require(series["number"] == number and series["proof_revision"] == proof
                 and series["inventory"] == inventory and series["inventory_sha256"] == digest
                 and series["contracts"] == len(claims), f"Different series evidence for {tag}")
        row["series_predecessor"] = series["predecessor"]
        recorded = series["primary_url"]
    else:
        _require(proof == commit, f"Unrecorded proof reuse at {tag}")
        row["publication_action"] = _action(root, folder, version)
        recorded = None
        if "HEAD:docs/catalogue.json" in files:
            previous = json.loads(files["HEAD:docs/catalogue.json"], object_pairs_hook=_fields)["papers"].get(number)
            if previous and previous["tag"] == tag:
                _require(previous["release_commit"] == commit == previous["proof_revision"],
                         f"Different catalogue identity for {tag}")
                recorded = previous["verification"]
    link = recorded if proof_link is None else proof_link
    result = re.fullmatch(re.escape(PUBLIC) + r"/actions/runs/([1-9][0-9]*)(?:/attempts/([1-9][0-9]*))?", link or "")
    _require(result and (recorded is None or recorded == link), f"Different proof link for {tag}")
    run, attempt = result.groups()
    row.update(proof_link=link, run_id=int(run), attempt=int(attempt) if attempt else None)
    if number == "002" and run == "46665682010" and attempt is None:
        _require(f"{commit}:{supplement}" in files, "Missing 002 supplemental receipt")
        raw = files[f"{commit}:{supplement}"]
        row["proof_workflow_result"] = _supplement(raw, _reference(commit, supplement, raw), proof, digest, len(claims))
    else:
        _require(attempt is not None, f"Missing verification attempt for {tag}")

    def source(path):
        raw = files[f"{commit}:{path}"]
        return json.loads(raw, object_pairs_hook=_fields), _reference(commit, path, raw)

    if number == "005" and f"{commit}:{base}data/independent-replay.json" in files:
        row["data_replay"] = _data_replay(source(base + "data/independent-replay.json"),
                                          source(base + "data/manifest.json"))
    for name, path in controls.items():
        if f"{commit}:{path}" in files:
            data, ref = source(path)
            kind, count = _test_input(name, data, claims)
            row["test_inputs"].append(dict(ref, kind=kind, rows=count))
    return row
