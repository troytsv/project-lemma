"""Build Problem 019 in a new directory with an explicitly supplied offline cache."""

import argparse
import hashlib
import json
import os
from pathlib import Path
import platform
import re
import shutil
import subprocess
from tempfile import TemporaryDirectory


HERE = Path(__file__).resolve().parent
SOURCES = ("paper.tex", "references.bib", "winners.tex")
TECTONIC = "Tectonic 0.17.0+20260731"
POPPLER = "pdftoppm version 26.11.0"
BUNDLE_URL = "https://relay.fullyjustified.net/default_bundle_v33.tar"
BUNDLE_FILE = "https,58,,47,,47,relay.fullyjustified.net,47,default_bundle_v33.tar"
BUNDLE_DIGEST = "6ffe055852f8faf66c0acbe1a7fb27f87b869a90bad1204f3bf4d9683f597c7c"
EPOCH = "1797033600"


def require(condition, message):
    if not condition:
        raise SystemExit(message)


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def tool(path, version_flag, expected):
    exe = shutil.which(path)
    require(exe is not None, f"Tool unavailable: {path}")
    version = subprocess.check_output([exe, version_flag], stderr=subprocess.STDOUT, text=True)
    first = version.splitlines()[0].strip()
    require(first == expected, f"Expected {expected}; got {first}")
    return exe, first


def run(command, cwd, log, env):
    with log.open("wb") as handle:
        result = subprocess.run(command, cwd=cwd, env=env, stdout=handle, stderr=subprocess.STDOUT)
    require(result.returncode == 0, f"Build command exited {result.returncode}; see {log}")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--cache", type=Path, required=True, help="populated Tectonic v33 cache directory")
    parser.add_argument("--out", type=Path, required=True, help="new directory outside the manuscript source")
    parser.add_argument("--tectonic", default="tectonic", help="Tectonic executable")
    parser.add_argument("--pdftoppm", default="pdftoppm", help="Poppler rendering executable")
    args = parser.parse_args()
    cache, out = args.cache.resolve(), args.out.resolve()
    require(not out.exists() and not out.is_relative_to(HERE), "Choose a fresh output directory outside the source tree")
    advertised = cache / "bundles" / "hashes" / BUNDLE_FILE
    assets = cache / "bundles" / "data" / BUNDLE_DIGEST
    require(advertised.is_file() and advertised.read_text(encoding="ascii").strip() == BUNDLE_DIGEST
            and assets.is_dir(), "The supplied cache lacks the pinned v33 bundle")
    tectonic, tectonic_version = tool(args.tectonic, "--version", TECTONIC)
    poppler, poppler_version = tool(args.pdftoppm, "-v", POPPLER)

    out.mkdir(parents=True)
    for name in SOURCES:
        shutil.copyfile(HERE / name, out / name)
    env = os.environ.copy()
    for key in ("BIBINPUTS", "BSTINPUTS", "TEXINPUTS", "TEXMFHOME", "TECTONIC_CONFIG_DIR"):
        env.pop(key, None)
    env["SOURCE_DATE_EPOCH"] = EPOCH
    with TemporaryDirectory(prefix="cache-", dir=out) as isolated:
        cache_copy = Path(isolated) / "tectonic"
        shutil.copytree(cache, cache_copy)
        env["TECTONIC_CACHE_DIR"] = str(cache_copy)
        run([tectonic, "--bundle", BUNDLE_URL, "--only-cached", "--keep-logs", "--keep-intermediates", "paper.tex"],
            out, out / "tectonic.log", env)
        pages = out / "render"
        pages.mkdir()
        run([poppler, "-r", "112", "-png", "paper.pdf", str(pages / "page")], out, out / "poppler.log", env)

    require((out / "paper.bbl").is_file() and (out / "paper.blg").is_file(), "Fresh bibliography was not generated")
    logs = (out / "paper.log").read_text(encoding="utf-8", errors="replace")
    logs += (out / "paper.blg").read_text(encoding="utf-8", errors="replace")
    critical = re.search(r"Overfull \\[hv]box|Missing character:|undefined (?:citations|references)|"
                         r"(?:Citation|Reference).*undefined|LaTeX Error|I couldn't open|Warning--",
                         logs, flags=re.IGNORECASE)
    require(critical is None, f"Inspect TeX/BibTeX diagnostics in {out}")
    (out / "build.json").write_text(json.dumps({
        "tectonic": tectonic_version,
        "poppler": poppler_version,
        "platform": platform.platform(),
        "bundle_sha256": BUNDLE_DIGEST,
        "source_date_epoch": EPOCH,
        "bundle_fonts": {p.relative_to(assets).as_posix(): sha(p) for p in sorted(assets.rglob("*"))
                         if p.is_file() and p.suffix.lower() in (".otf", ".ttf", ".tfm", ".pfb")},
        "sources": {name: sha(out / name) for name in SOURCES},
        "pdf_sha256": sha(out / "paper.pdf"),
        "bibliography_sha256": sha(out / "paper.bbl"),
        "render_dpi": 112,
    }, indent=2) + "\n", encoding="utf-8")
    print(sha(out / "paper.pdf"), out / "paper.pdf")


if __name__ == "__main__":
    main()
