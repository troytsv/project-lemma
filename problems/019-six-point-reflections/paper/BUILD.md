# Offline manuscript build

This is the source for *Reflections of Six Progression-Free Points in Prime Fields*, version 2.0.0, dated 12 December 2026.

## PDF and page renders

Use Python 3.10 or newer, Tectonic `0.17.0+20260731`, Poppler `26.11.0`, and an already populated Tectonic v33 cache. The build checks bundle identity `6ffe055852f8faf66c0acbe1a7fb27f87b869a90bad1204f3bf4d9683f597c7c` and sets `SOURCE_DATE_EPOCH=1797033600`. Supply the cache explicitly. The script stages `paper.tex`, `winners.tex` and `references.bib` in a fresh output directory and typesets with an isolated copy of that cache and `--only-cached`. It generates the bibliography from those inputs. Use `--tectonic` and `--pdftoppm` to supply executable paths if they are outside `PATH`.

```text
python -B build.py --cache /path/to/populated/tectonic-cache --out /new/output-directory
```

`paper.pdf`, `paper.bbl`, the 112 dpi page renders, typesetting and bibliography logs, and `build.json` are written to the output directory. The receipt records source, cached font, PDF and bibliography hashes. To compare builds, rerun with a different fresh output directory and compare the PDF and bibliography hashes. Byte equality across operating systems or font configurations requires a separate test.

## Manuscript audit

Use Python with assertions enabled and `pypdf==7.1.1`. Supply the PDF and keep the archive's `paper`, `formal` and `checks` directories together. The audit verifies SHA-256 pins for included formal sources and public numerical data, with text newlines normalized to LF. It checks the proof entry points and compares the printed tables with that data. It also recomputes the original-object examples and finite projection bounds, then verifies the PDF metadata, embedded fonts and literal link targets. The link annotations are read locally.

```text
python -B check_paper.py --pdf /new/output-directory/paper.pdf
```

The audit covers the manuscript and its numerical examples. See the tagged problem guide and proof entry point for the separate Lean replay.
