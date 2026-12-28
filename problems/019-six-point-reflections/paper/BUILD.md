# Offline manuscript build

This is the source for *Reflections of Six Progression-Free Points in Prime Fields*, version 2.0.6, dated 28 December 2026.

## PDF and page renders

Use Python 3.10 or newer, Tectonic `0.17.0+20260731`, Poppler `26.11.0`, and an already populated Tectonic v33 cache. The build checks bundle identity `6ffe055852f8faf66c0acbe1a7fb27f87b869a90bad1204f3bf4d9683f597c7c` and sets `SOURCE_DATE_EPOCH=1798459200`. Supply the cache explicitly. The script stages `paper.tex`, `winners.tex` and `references.bib` in a fresh output directory and typesets with an isolated copy of that cache and `--only-cached`. It generates the bibliography from those inputs. Use `--tectonic` and `--pdftoppm` to supply executable paths if they are outside `PATH`.

```text
python -B build.py --cache /path/to/populated/tectonic-cache --out /new/output-directory
```

`paper.pdf`, `paper.bbl`, the 112 dpi page renders, typesetting and bibliography logs, and `build.json` are written to the output directory. The receipt records source, cached font, PDF and bibliography hashes. To compare builds, rerun with a different fresh output directory and compare the PDF and bibliography hashes. Byte equality across operating systems or font configurations requires a separate test.

## Manuscript audit

Use Python 3.10 or newer with assertions enabled and `pypdf==7.1.1`. Keep the archive's `paper`, `formal` and `checks` directories together. From `paper`, check the included PDF or supply the output from the build above.

```text
python -B check_paper.py --pdf paper.pdf
python -B check_paper.py --pdf /new/output-directory/paper.pdf
```

The default check expects version 2.0.6. It checks the PDF metadata, running heads, closing headings, embedded fonts and link annotations offline. It checks 16 formal and numerical source hashes after normalizing text newlines to LF, reads the proof entry points and compares all 46 representatives against the recorded data. It recomputes the worked examples and finite projection bounds. For 2.0.6 it also checks that each caption immediately precedes its table heading in the extracted text. Follow the six table links in the PDF to check that the caption and the first row are both in view.

The deletion argument uses two different counts. The checker reconstructs the printed calculation from all eligible lines and finds 22, 59, 526, 486 and 630 normalized lists in forms A–E, a total of 1,723. It tests these lists over the integers and relevant primes. As a control, omitting the diagonal test leaves 32 lines in B instead of 28. The checker separately verifies the formal calculation’s count of 665 ordered lists against the pinned evidence. See the tagged problem guide and proof entry point for the separate Lean replay.

PDF extraction can flatten superscripts and return control characters for mathematical symbols. The checker handles the minus sign in form E explicitly. Inspect the page renders for typography.

### Checking earlier PDFs

The version 2.0.1 PDF is dated 12 December 2026 and cites the version 2.0.0 proof release. Versions 2.0.2, 2.0.3 and 2.0.4 are dated 13 December 2026 and each cites its own release. Version 2.0.5 is dated 19 December 2026 and cites its own release. Select the matching edition when supplying an earlier PDF. [Version 2.0.1](https://github.com/troytsv/project-lemma/releases/tag/six-point-reflections-v2.0.1) · [Version 2.0.2](https://github.com/troytsv/project-lemma/releases/tag/six-point-reflections-v2.0.2) · [Version 2.0.3](https://github.com/troytsv/project-lemma/releases/tag/six-point-reflections-v2.0.3) · [Version 2.0.4](https://github.com/troytsv/project-lemma/releases/tag/six-point-reflections-v2.0.4) · [Version 2.0.5](https://github.com/troytsv/project-lemma/releases/tag/six-point-reflections-v2.0.5)

```text
python -B check_paper.py --edition 2.0.1 --pdf /path/to/v2.0.1/paper.pdf
python -B check_paper.py --edition 2.0.2 --pdf /path/to/v2.0.2/paper.pdf
python -B check_paper.py --edition 2.0.3 --pdf /path/to/v2.0.3/paper.pdf
python -B check_paper.py --edition 2.0.4 --pdf /path/to/v2.0.4/paper.pdf
python -B check_paper.py --edition 2.0.5 --pdf /path/to/v2.0.5/paper.pdf
```
