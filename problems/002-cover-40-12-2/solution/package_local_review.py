"""Build and verify a local Problem 002 v2.0 review from explicit source and evidence."""
import argparse
from hashlib import sha256
from io import BytesIO
import json
import os
from pathlib import Path, PurePosixPath
import re
import subprocess
import tarfile
from tempfile import TemporaryDirectory
from zipfile import ZIP_DEFLATED, ZipFile, ZipInfo

PROBLEM = "problems/002-cover-40-12-2"
UPSTREAM = "problems/001-mills-number-14/formal/"
PREFIX = "cover-40-12-2-v2.0.0"
EPOCH = "1796040000"
DATE = (2026, 11, 30, 12, 0, 0)
AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
PRINCIPAL = {"CoverForty.no_fifteen", "CoverForty.ratio_four_exact",
             "CoverForty.ratio_classification"}
CERTS = f"{PROBLEM}/checkpoint4/orbit-certificates/"


def digest(data):
    return sha256(data).hexdigest()


def json_data(data):
    return json.loads(data.decode("utf-8-sig"))


def manifest(entries):
    return "".join(f"{digest(data)}  {name}\n" for name, data in sorted(entries.items())).encode("ascii")


def scope(name):
    return (not name.startswith("problems/") or name == "problems/README.md" or
            name.startswith(PROBLEM + "/") or name.startswith(UPSTREAM))


def source_snapshot(repo, revision):
    def git(*arguments):
        return subprocess.check_output(["git", "-C", str(repo), *arguments])
    revision = git("rev-parse", revision + "^{commit}").decode().strip()
    with tarfile.open(fileobj=BytesIO(git("archive", "--format=tar", revision))) as tar:
        source = {item.name: tar.extractfile(item).read() for item in tar
                  if item.isfile() and scope(item.name)}
    return revision, source


def zread(archive):
    names = archive.namelist()
    assert len(names) == len(set(names)), "Duplicate ZIP member"
    for name in names:
        path = PurePosixPath(name)
        assert not path.is_absolute() and path.as_posix() == name
        assert "\\" not in name and ":" not in name and ".." not in path.parts
    assert archive.testzip() is None, "ZIP checksum error"
    return {name: archive.read(name) for name in names}


def write_zip(path, data, comment):
    with ZipFile(path, "w", compression=ZIP_DEFLATED) as archive:
        archive.comment = comment.encode("ascii")
        for name, contents in sorted(data.items()):
            info = ZipInfo(name, DATE)
            info.create_system = 3
            info.external_attr = 0o100644 << 16
            archive.writestr(info, contents, compress_type=ZIP_DEFLATED)
    with ZipFile(path) as archive:
        assert zread(archive) == data


def snapshot_digests(directory):
    index = (directory / "snapshot.json").read_bytes()
    for name, expected in json_data(index).items():
        assert digest((directory / "source" / name).read_bytes()) == expected, name
    return index


def verify_gate(raw, source):
    text = raw.decode("utf-8-sig").replace("\r\n", "\n")
    assert "Lean theorem contracts and axiom checks passed." in text
    claims = json_data(source[f"{PROBLEM}/formal/theorem-contracts.json"])["claims"]
    expected = {claim["id"]: claim["theorem"] for claim in claims}
    assert len(expected) == len(claims) == 39 and PRINCIPAL <= set(expected.values())
    actual, independent = {}, {}
    for ident, name, axioms in re.findall(r"^(\S+) \| (\S+) \| axioms: (.+)$", text, re.M):
        assert axioms == "none" or set(axioms.split(", ")) <= AXIOMS, (name, axioms)
        results = independent if name.startswith("LemmaPublicationGateExpected") else actual
        assert ident not in results, ident
        results[ident] = name
    assert expected == actual and set(expected) == set(independent)


def verify_certificates(source):
    index = json_data(source[CERTS + "index.json"])
    choices = index["cases"]
    assert [item["case"] for item in choices] == list(range(1, 16))
    rows = ["case\tdoubles\trooted-branches\tnodes\tsparse-queries\tsha256"]
    for case in choices:
        number = case["case"]
        raw = source[CERTS + case["archive"]]
        assert len(raw) == case["bytes"] and digest(raw) == case["sha256"]
        with ZipFile(BytesIO(raw)) as outer:
            files = zread(outer)
        metadata = json_data(files["metadata.json"])
        plan = json_data(files["plan.json"])
        assert metadata["case"] == plan["case"] == number
        assert digest(files["plan.json"]) == metadata["plan_sha256"]
        assert digest(files["catalogue.lean"]) == plan["catalogue_sha256"]
        assert digest(files["terminal.lean"]) == plan["terminal"]["source_sha256"]
        assert len(plan["catalogue"]["classes"]) >= len(plan["branches"])
        seen, queries, nodes = set(), plan["terminal"].get("queries", int("incompatible_pair_after_exception" in plan["terminal"])), 0
        doubles = len(plan["fixed_base"]) - 5
        assert plan["terminal"]["target"] == 15 - 3 * doubles
        for branch in plan["branches"]:
            root = branch["required"]
            assert root not in seen and set(branch["assumed_gone"]) == seen
            seen.update(plan["catalogue"]["classes"][str(root)])
            name = f"branches/{root}.zip"
            data = files.pop(name)
            assert len(data) == branch["archive_bytes"] and digest(data) == branch["archive_sha256"]
            with ZipFile(BytesIO(data)) as inner:
                nested = zread(inner)
            assert set(nested) == {"metadata.json", "tree.json", "hints.bin"}
            inner_meta, tree = map(json_data, (nested["metadata.json"], nested["tree.json"]))
            assert inner_meta["case"] == tree["case"] == number
            assert tree["required"] == root
            assert tree["base"] == branch["base"] == [root, *plan["fixed_base"]]
            assert tree["pool"] == branch["pool"]
            assert tree["need"] == branch["remaining_target"] == 14 - doubles
            assert set(tree["assumed_gone"]) == set(branch["assumed_gone"])
            assert digest(nested["tree.json"]) == branch["tree_sha256"] == inner_meta["tree_sha256"]
            assert digest(nested["hints.bin"]) == branch["tapes_sha256"] == inner_meta["tapes_sha256"]
            queries += branch["queries"]
            nodes += branch["nodes"]
        assert set(files) == {"metadata.json", "plan.json", "catalogue.lean", "terminal.lean"}
        assert len(plan["branches"]) == case["branches"] and nodes == case["nodes"]
        assert queries == case["queries"], (number, queries, case["queries"])
        rows.append(f"{number}\t{doubles}\t{case['branches']}\t{nodes}\t{queries}\t{case['sha256']}")
    return ("\n".join(rows) + "\n").encode("ascii")


def verify_paper(archive, original, cache):
    with TemporaryDirectory() as directory:
        with ZipFile(archive) as source:
            source.extractall(directory)
        paper = Path(directory) / PREFIX / PROBLEM / "paper"
        (paper / "paper.pdf").unlink()
        env = {**os.environ, "SOURCE_DATE_EPOCH": EPOCH, "TECTONIC_CACHE_DIR": str(cache.resolve())}
        result = subprocess.run(["tectonic", "--only-cached", "--keep-logs", "paper.tex"],
                                cwd=paper, env=env, check=True, capture_output=True)
        assert (paper / "paper.pdf").read_bytes() == original, "PDF rebuild byte mismatch"
        trace = (paper / "paper.log").read_text(encoding="utf-8")
        assert not re.search(r"Overfull|undefined references|undefined citations|^LaTeX Warning", trace,
                             re.M | re.I)
        return result.stdout + result.stderr


def cold_evidence(directory, source, final):
    index = snapshot_digests(directory)
    for name, expected in json_data(index).items():
        assert name in source and digest(source[name]) == expected, ("Snapshot drift", name)
    log = (directory / "rebuild.log").read_bytes()
    text = log.decode("utf-8-sig")
    begin = re.search(r"^BUILD_BEGIN sources=(\d+) manifests=(\d+) workers=(\d+) existing_oleans=(\d+)", text, re.M)
    assert begin and int(begin[4]) == 0
    files = {"cold-snapshot.json": index, "cold-rebuild.log": log}
    progress = re.findall(r"^PASS (\d+)/(\d+) \S+ sha256=", text, re.M)
    if not final:
        checked = max(int(n) for n, _ in progress) if progress else 0
        return files, f"The cold replay started with zero Problem 002 artifacts. The attached snapshot reports {checked} of {begin[1]} modules so far."
    summary = (directory / "final.json").read_bytes()
    receipt = json_data(summary)
    gate = (directory / "gate.log").read_bytes()
    verify_gate(gate, source)
    assert receipt["gate_exit"] == 0 and receipt["contracts"] == 39
    assert receipt["snapshot_sha256"] == digest(index) and receipt["gate_sha256"] == digest(gate)
    assert receipt["modules"] == int(begin[1])
    assert f"BUILD_SUCCESS modules={receipt['modules']} " in text
    files.update({"cold-result.json": summary, "cold-gate.log": gate})
    return files, (f"A cold Problem 002 replay built all {receipt['modules']} modules with pinned upstream dependencies "
                   f"and passed the 39-contract gate in {receipt['elapsed_seconds']:.1f} seconds.")


def independent_evidence(directory, final):
    summaries = {}
    for mode in ("export", "native", "fresh", "lean4lean"):
        report = directory / f"{mode}.json"
        if not report.is_file():
            continue
        receipt = json_data(report.read_bytes())
        assert receipt["mode"] == mode
        if mode == "export":
            assert PRINCIPAL <= set(receipt["args"])
        summaries[mode] = receipt
    if final:
        assert {"export", "lean4lean"} <= set(summaries), "Principal independent replay still pending"
    files = {f"independent-{mode}.json": (directory / f"{mode}.json").read_bytes()
             for mode in summaries}
    lines = []
    olean_hashes = {receipt["olean_sha256"] for receipt in summaries.values()}
    assert len(olean_hashes) <= 1, "Principal replay receipts identify different artifacts"
    for mode, receipt in summaries.items():
        assert isinstance(receipt["exit"], (int, type(None)))
        outcome = ("passed" if receipt["status"] == "complete" and receipt["exit"] == 0
                   else f"{receipt['status']} (exit {receipt['exit']})")
        labels = {"native": "Compiled-artifact leanchecker", "fresh": "Fresh leanchecker",
                  "export": "Principal proof export", "lean4lean": "Independent Lean4Lean replay"}
        lines.append(f"{labels[mode]} {outcome} in {receipt['wall_s']:.1f} seconds.")
    if "lean4lean" not in summaries:
        lines.append("The independent Lean4Lean replay of the principal proof remains pending.")
    return files, " ".join(lines)


def verify_review(path):
    with ZipFile(path) as archive:
        files = zread(archive)
    recorded = files.pop("REVIEW-SHA256SUMS.txt")
    assert manifest(files) == recorded
    sources_name, = (name for name in files if name.endswith(("-sources.zip", "-sources-prefinal.zip")))
    pdf_name = PREFIX + ".pdf"
    assert manifest({name: files[name] for name in (sources_name, pdf_name)}) == files["SHA256SUMS.txt"]
    with ZipFile(BytesIO(files[sources_name])) as archive:
        sources = zread(archive)
    assert all(name.startswith(PREFIX + "/") for name in sources)
    sources = {name.removeprefix(PREFIX + "/"): data for name, data in sources.items()}
    assert manifest(sources) == files["SOURCE-SHA256SUMS.txt"]
    assert sources[f"{PROBLEM}/paper/paper.pdf"] == files[pdf_name]
    assert verify_certificates(sources) == files["certificate-archive-audit.tsv"]
    for name, expected in json_data(files["cold-snapshot.json"]).items():
        assert digest(sources[name]) == expected
    verify_gate(files["principal-gate.log"], sources)
    if "cold-result.json" in files:
        receipt = json_data(files["cold-result.json"])
        assert receipt["gate_exit"] == 0 and receipt["contracts"] == 39
        assert receipt["snapshot_sha256"] == digest(files["cold-snapshot.json"])
        assert receipt["gate_sha256"] == digest(files["cold-gate.log"])
        verify_gate(files["cold-gate.log"], sources)
    return len(sources), len(files) + 1


def main():
    if not __debug__:
        raise RuntimeError("Run the package checker without Python optimization.")
    parser = argparse.ArgumentParser(description=__doc__)
    import sys
    if sys.argv[1:2] == ["--verify"]:
        verifier = argparse.ArgumentParser(description="Validate an existing review ZIP.")
        verifier.add_argument("--verify", type=Path, required=True)
        checked = verifier.parse_args().verify
        files, entries = verify_review(checked)
        print(f"Verified {files} source files and {entries} review entries.")
        print(f"Review SHA-256 {digest(checked.read_bytes())}")
        return
    parser.add_argument("--repo", type=Path, required=True)
    parser.add_argument("--revision", required=True)
    parser.add_argument("--output", type=Path, required=True)
    parser.add_argument("--cache", type=Path, required=True)
    parser.add_argument("--gate", type=Path, required=True)
    parser.add_argument("--cold", type=Path, required=True)
    parser.add_argument("--independent", type=Path, required=True)
    parser.add_argument("--conventional", type=Path, required=True)
    parser.add_argument("--prefinal-paper", type=Path,
                        help="Prefix Git with the cold source snapshot and this draft paper directory")
    args = parser.parse_args()
    prefinal = args.prefinal_paper is not None
    assert not args.output.exists()
    revision, source = source_snapshot(args.repo, args.revision)
    origins = {}
    if prefinal:
        for name, expected in json_data(snapshot_digests(args.cold)).items():
            data = (args.cold / "source" / name).read_bytes()
            if source.get(name) != data:
                origins[name] = {"sha256": expected, "origin": "cold source snapshot"}
                source[name] = data
        for name in ("paper.tex", "paper.pdf"):
            key = f"{PROBLEM}/paper/{name}"
            data = (args.prefinal_paper / name).read_bytes()
            if source.get(key) != data:
                origins[key] = {"sha256": digest(data), "origin": "paper overlay"}
                source[key] = data
    else:
        assert b'version: "2.0.0"' in source[f"{PROBLEM}/CITATION.cff"]
    assert b"version 2.0.0" in source[f"{PROBLEM}/paper/paper.tex"]
    gate = args.gate.read_bytes()
    verify_gate(gate, source)
    conventional = args.conventional.read_bytes()
    assert b"PASS 10 replay commands" in conventional
    cold, cold_status = cold_evidence(args.cold, source, not prefinal)
    alternate, alternate_status = independent_evidence(args.independent, not prefinal)
    evidence = cold | alternate | {
        "principal-gate.log": gate,
        "conventional-replay.log": conventional,
        "certificate-archive-audit.tsv": verify_certificates(source),
        "source-origin.json": (json.dumps({"git": revision, "overlays": origins}, indent=2) + "\n").encode(),
        "SOURCE-SHA256SUMS.txt": manifest(source),
    }
    title = "Pre-final local review" if prefinal else "Local review"
    source_note = (f"The source ZIP combines Git {revision}, the recorded cold source inputs "
                   "and the v2.0 manuscript. The overlay manifest identifies every replacement. "
                   "Draft repository metadata may still describe the previous checkpoint."
                   if origins else f"Every source file is from Git {revision}.")
    review = f"""# Problem 002 v2.0.0 — {title}

Lean verifies the unrestricted fifteen-block exclusion, the equality
C(40,12,2) = 16, and the full ratio family. The pinned principal gate passed
all 39 contracts. The conventional replay independently completed its ten
commands. Historical priority remains open.

{source_note}

The source ZIP contains the proof specifications, the compact certificates
for all fifteen orbit checks, the separate first-marking proof and the
rebuild programs. The archive audit checks the digests and membership of
each case ZIP and of every nested rooted certificate. A fresh extraction
reproduced the 12-page PDF byte for byte with SOURCE_DATE_EPOCH={EPOCH}.

## Replay evidence

{cold_status}

{alternate_status}

See the extracted Problem 002 file formal/VERIFICATION.md for the pinned
Lean rebuild and solution/replay.py for the conventional replay. Run the
source package's solution/package_local_review.py with --verify and this
review ZIP to recheck its manifests, theorem receipts and nested certificates.
"""
    suffix = "-prefinal" if prefinal else ""
    assets = {}
    pdf = source[f"{PROBLEM}/paper/paper.pdf"]
    with TemporaryDirectory(dir=args.output.resolve().parent) as temporary:
        temporary = Path(temporary)
        name = PREFIX + "-sources" + suffix + ".zip"
        source_zip = temporary / name
        write_zip(source_zip, {f"{PREFIX}/{name}": data for name, data in source.items()},
                  f"{title} {revision}")
        evidence["paper-rebuild.log"] = verify_paper(source_zip, pdf, args.cache)
        assets = {PREFIX + ".pdf": pdf, name: source_zip.read_bytes()}
        files = assets | evidence | {"REVIEW.md": review.encode("utf-8"),
                                     "SHA256SUMS.txt": manifest(assets)}
        files["REVIEW-SHA256SUMS.txt"] = manifest(files)
        archive = temporary / ("problem-002-local-review-v2.0.0" + suffix + ".zip")
        write_zip(archive, files, title)
        assert verify_review(archive) == (len(source), len(files))
        args.output.mkdir()
        for name, contents in files.items():
            (args.output / name).write_bytes(contents)
        final = args.output / archive.name
        final.write_bytes(archive.read_bytes())
        print(f"Verified {len(source)} source files and {len(files)} review entries.")
        print(f"Review SHA-256 {digest(final.read_bytes())}")
        print(final.resolve())


if __name__ == "__main__":
    main()
