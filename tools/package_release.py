"""Package a committed Project Lemma investigation and its exact manuscript."""
import argparse
import hashlib
import io
import json
import posixpath
import re
import subprocess
import tarfile
import zipfile
from datetime import datetime, timezone
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
PROBLEM = "problems/001-mills-number-14"
SCOPE = "tools/archive-scope.json"

def git(*args):
    return subprocess.check_output(["git", "-C", str(ROOT), *args])

def source_files(tree, problem):
    """Read the scope from this Git archive, never from the packager's checkout."""
    entries = {m.name: m for m in tree if m.isfile()}
    compact = SCOPE in entries
    if compact and json.load(tree.extractfile(entries[SCOPE])) != {"version": 2}:
        raise ValueError("unknown release archive scope")
    # Historical 002 archives predate the dependency on the Mills-number Lake project.
    include_upstream = (problem == "problems/002-cover-40-12-2" and
                        problem + "/formal/theorem-contracts.json" in entries)
    extra = {"problems/README.md"}
    if problem in (
        "problems/003-four-point-restricted-sums", "problems/004-sparse-critical-sumsets",
        "problems/006-nut-graphs-order-19n", "problems/007-dihedral-difference-bases",
        "problems/008-petersen-gap-labellings", "problems/009-zebra-paths",
        "problems/010-latin-rectangle-imbalance",
    ):
        extra.update(f"{PROBLEM}/formal/{name}" for name in
                     ("lean-toolchain", "lakefile.toml", "lake-manifest.json"))
    if compact:
        if problem == "problems/002-cover-40-12-2":
            extra.update("docs/papers/002/" + name for name in
                         ("Statement.lean", "proof-map.tex", "proof-map.pdf"))
        # Follow only direct, literal links from this paper to a sibling's README.
        for path, entry in entries.items():
            if path.startswith(problem + "/") and path.endswith(".md"):
                text = tree.extractfile(entry).read().decode()
                for link in re.findall(r"\]\((\.\./[^)\s?#]+/README\.md)(?:[?#][^)\s]*)?\)", text):
                    target = posixpath.normpath(posixpath.join(posixpath.dirname(path), link))
                    if re.fullmatch(r"problems/[0-9]{3,}-[a-z0-9-]+(?:/[a-z0-9-]+)*/README\.md", target):
                        extra.add(target)
        if missing := extra - entries.keys():
            raise ValueError(f"missing archive inputs: {sorted(missing)}")
    return {name: tree.extractfile(entry).read() for name, entry in entries.items()
            if name in extra or name.startswith(problem + "/")
            or (include_upstream and name.startswith(PROBLEM + "/formal/"))
            or (not name.startswith("problems/") and not (compact and name.startswith("docs/papers/")))}

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("output", type=Path)
    parser.add_argument("--rev", default="HEAD")
    parser.add_argument("--problem", default=PROBLEM.split("/")[-1],
                        help="Numbered directory name under problems/")
    parser.add_argument("--tag", help="Release tag ending in -v<the CFF version>")
    args = parser.parse_args()
    if not re.fullmatch(r"[0-9]{3,}-[a-z0-9]+(?:-[a-z0-9]+)*", args.problem):
        parser.error("expected a numbered problem directory name")
    problem = "problems/" + args.problem
    commit = git("rev-parse", "--verify", "--end-of-options", args.rev + "^{commit}").decode().strip()
    citation = git("show", f"{commit}:{problem}/CITATION.cff").decode()
    version_line = next((s for s in citation.splitlines() if s.startswith("version: ")), None)
    if version_line is None:
        parser.error("set the release version in the problem's CITATION.cff before packaging")
    version = version_line.split(": ", 1)[1].strip().strip("\"'")
    default_prefix = "mills-14" if problem == PROBLEM else args.problem.split("-", 1)[1]
    stem = args.tag or f"{default_prefix}-v{version}"
    if not re.fullmatch(r"[a-z0-9]+(?:-[a-z0-9]+)*-v[0-9]+(?:\.[0-9]+){2}", stem) or not stem.endswith("-v" + version):
        parser.error("expected a safe release tag matching the quoted CFF version")
    epoch = int(git("show", "-s", "--format=%ct", commit))
    timestamp = datetime.fromtimestamp(epoch, timezone.utc).timetuple()[:6]
    args.output.mkdir(parents=True, exist_ok=True)
    with tarfile.open(fileobj=io.BytesIO(git("archive", "--format=tar", commit))) as tree:
        files = source_files(tree, problem)
    archive = args.output / (stem + "-sources.zip")
    paper = args.output / (stem + ".pdf")
    with zipfile.ZipFile(archive, "w") as output:
        output.comment = commit.encode("ascii")
        for name, data in sorted(files.items()):
            entry = zipfile.ZipInfo(f"{stem}/{name}", timestamp)
            entry.create_system = 3
            entry.external_attr = 0o100644 << 16
            output.writestr(entry, data, compress_type=zipfile.ZIP_DEFLATED)
    paper.write_bytes(files[problem + "/paper/paper.pdf"])
    hashes = [f"{hashlib.sha256(f.read_bytes()).hexdigest()}  {f.name}" for f in (paper, archive)]
    (args.output / "SHA256SUMS.txt").write_bytes(("\n".join(hashes) + "\n").encode("ascii"))
    print(commit, *hashes, sep="\n")

if __name__ == "__main__":
    main()
