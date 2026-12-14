"""Check the style editions against the 25 tagged compact editions."""

import argparse
from hashlib import sha256
import json
import os
from pathlib import Path
import re
import subprocess
import sys

import verify_compact as compact
from verify_series import FIELDS, TOOLS, git, require, selected, tree


BASE = "be9e4f26dbda02610b57061bd533a496afeff1a7"
COMPACT = "8b1a1f4585a7d320fcbbccc157c348abc822cac2"


def editions(current):
    old = json.loads(git("show", BASE + ":editions/series.json"))
    require(all(current.get(tag) == row for tag, row in old.items()), "Historical editions changed")
    previous = compact.editions(json.loads(git("show", COMPACT + ":editions/series.json")))
    series = []
    for n, prior, paper in previous:
        stem, patch = prior.rsplit(".", 1)
        tag = f"{stem}.{int(patch) + 1}"
        row = current.get(tag, {})
        expected = dict(paper, predecessor=prior, version=tag.rsplit("-v", 1)[1])
        for key in (*FIELDS, "number", "version"):
            require(row.get(key) == expected[key], f"{tag} missing or changed {key}")
        series.append((n, tag, row))
    require(len(current) == len(old) + len(series), "Unexpected additional editions")
    return series


def proof(series):
    previous, base, current = tree(COMPACT), tree(BASE), tree("HEAD")
    editorial = re.compile(
        r"problems/(?:README\.md|\d{3}-[^/]+/(?:README\.md|PUBLICATION\.md|CITATION\.cff|"
        r"paper/(?:[^/]+\.(?:tex|bib)|paper\.(?:pdf|bbl)))|"
        r"019-six-point-reflections/paper/(?:BUILD\.md|check_paper\.py)|02[456]-[^/]+/paper/readback\.py)")
    for path in base.keys() | current.keys():
        if base.get(path) == current.get(path) or path == ".github/workflows/style-editions.yml":
            continue
        if (path.startswith(("problems/", ".github/")) or path.endswith(".lean")
                or path in {"tools/verify_series.py", "tools/verify_compact.py"}):
            require(editorial.fullmatch(path) and current.get(path, "100644:").startswith("100644:"),
                    f"Unexpected change against {BASE} at {path}")

    inputs = compact.PACKAGING | {"docs/papers/002/Statement.lean"}
    total = 0
    for n, _, row in series:
        tag = row["predecessor"]
        require(git("rev-parse", "refs/tags/" + tag + "^{commit}").decode().strip() == COMPACT,
                f"Published tag moved: {tag}")
        inputs.update(selected(previous, n, row))
        inputs.update(selected(current, n, row))
        raw = git("show", "HEAD:" + row["inventory"])
        count = len(json.loads(raw)["claims"])
        require(sha256(raw).hexdigest() == row["inventory_sha256"] and count == row["contracts"],
                f"{n} statement inventory changed")
        total += count
        print(n, tag, COMPACT, count, "statements", row["primary_url"])
    for path in sorted(inputs):
        require(previous[path] == base[path] == current[path], f"Changed proof input {path}")
    require(len(inputs) == 2114 and total == 422, "Coverage changed")
    subprocess.run([sys.executable, "-B", TOOLS + "referee_statements.py"], check=True)
    env = dict(os.environ, PATH="", PROJECT_LEMMA_TEST_LEAN="")
    subprocess.run([sys.executable, "-B", "tools/tests/test_referee.py", "-v"], env=env, check=True)
    print("Compared 2,114 distinct inputs and 422 statements. No Lean replay.")


def manuscripts(series):
    sys.path.insert(0, TOOLS)
    from check_edition import series_source

    for number, tag, row in series:
        directory = Path(row["folder"]) / "paper"
        source = git("show", "HEAD:" + directory.as_posix() + "/paper.tex").decode()
        series_source(source, number, row["version"], tag, directory)
    subprocess.run([sys.executable, "-B", "tools/tests/test_publication_edition.py"], check=True)
    compact.manuscripts(series)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("stage", choices=["proof", "manuscripts"])
    args = parser.parse_args()
    head = git("rev-parse", "HEAD").decode().strip()
    require(head == os.environ.get("GITHUB_SHA", head), "Wrong checkout")
    print("Style edition commit", head, flush=True)
    data = editions(json.loads(git("show", "HEAD:editions/series.json")))
    {"proof": proof, "manuscripts": manuscripts}[args.stage](data)
