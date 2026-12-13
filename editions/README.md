# December 2026 editions

The [edition index](series.json) identifies the previous version, proof revision, verification run, statement inventory and PDF checksum for each paper. The mathematical claims are unchanged. The revised papers share a common layout and make the main arguments easier to follow.

Each source archive contains the cited paper under its numbered directory in `problems/`. The [online catalogue](https://troytsv.github.io/project-lemma/) links to the current versions.

## Verification

The [series workflow](../.github/workflows/series-editions.yml) compares Git objects against the verified sources, checks the statements and rebuilds the manuscripts from clean directories. It reuses the earlier Lean results. The publication record in each paper's directory gives the scope of its checks and any exceptions.

To reproduce the comparison in a full repository checkout at an edition tag, run the following commands from the root with Python 3.12 and TeX Live installed.

```sh
python3 -B tools/verify_series.py proof
python3 -B tools/verify_series.py manuscripts
```

The hosted build uses pdfLaTeX to check portability. The published PDFs use Tectonic with `SOURCE_DATE_EPOCH=1797033600`. Their hashes identify the published files.
