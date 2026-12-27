# Verification record for Problem 036

## Version 1.0.0 · 27 December 2026

Troy Valiyaparampil, [Imbalance of Latin Rectangles at Fixed and Growing Height](paper/paper.pdf). Project Lemma 036, preprint. [Citation](CITATION.cff) · [Reader’s guide](README.md) · [Prior work](PRIORITY.md)

For each pair of symbols, add up their distances within the rows. The imbalance is the sum of the absolute differences between those totals and their mean. Theorem 1 bounds the least imbalance above and below by positive multiples of $n^3$ throughout $2\le k\le\alpha n$ for each fixed $0<\alpha<6/\pi^2$ and all sufficiently large widths $n$. Theorem 2 gives a limit and a finite error bound at every fixed height $k\ge2$. It describes the limit using arbitrary permutation rows, with a correction for their width.

### Where to check a claim

[Statement.lean](Statement.lean) gives the propositions. The [inventory](formal/theorem-contracts.json) matches their identifiers with the Lean declarations. The [guide to the formalization](formal/README.md) gives a proof map and the exact hypotheses.

| Question | Statements |
| --- | --- |
| How do the entries in a row give the position of a symbol? | [Displayed entries and column condition](Statement.lean#L597) |
| What are the constants and rounding rules in Theorem 1? | [Uniform bounds](Statement.lean#L573) and [both roundings](Statement.lean#L585) |
| What happens at the floor of the critical height? | [Quadratic lower bound](Statement.lean#L631) for $n\ge24$. The upper bound here is cubic. |
| Which finite estimates imply Theorem 1? | [Lower bound](Statement.lean#L648) and [upper bound](Statement.lean#L407) |
| How is the cost of column repair bounded? | [Initial expected score](Statement.lean#L208) and [one assignment satisfying all requirements](Statement.lean#L933) |
| What is the limit for fixed height? | [Infimum over all widths](Statement.lean#L753) and [the limit with both numerical bounds](Statement.lean#L917) |
| What if the height varies? | [Finite comparison](Statement.lean#L822) and [tracking the moving limit](Statement.lean#L874) |

The proof of the lower bound $1/12$ uses the argument of [Project Lemma 010](https://github.com/troytsv/project-lemma/releases/tag/latin-rectangle-imbalance-v1.0.4). The [median estimate](formal/MedianCuts.lean) and [limit argument](formal/MedianLimit.lean) are included in this proof. No files from an earlier release are needed.

### Reproduction

Extract the complete [source archive](https://github.com/troytsv/project-lemma/releases/tag/latin-rectangle-heights-v1.0.0). Keep the directory names and the shared checker under `tools/`. From the extracted root on Linux, use Python 3.10 or newer, Git and Lean 4.36.0 with Lake. Choose a fresh output directory. The first cache command retrieves upstream library dependencies.

```sh
set -eu
cd problems/036-latin-rectangle-heights
python3 -I -B -X utf8 verification/examples.py
cd formal
python3 -I -B -X utf8 replay.py --sources
targets=$(python3 -I -B -X utf8 replay.py --cache-modules)
lake exe cache get $targets
lake env python3 -I -B -X utf8 -u replay.py --output ../replay
```

The [example checks](verification/examples.py) cover the distances, ties and boundary cases. At three rows and four columns they give a minimum score of 2 without the column condition and 4 with it. These finite comparisons are separate from the general Lean proof.

### What the full audit tests

The [proof driver](formal/replay.py) compiles 106 modules from source. The referee checks 1,274 local kernel declarations and compares 137 exact types with the statement file. Only propositional extensionality, choice and quotient soundness are allowed. The dependency checks follow 23 selected declarations through both their types and their proofs.

The 304 altered statements are tested in three ways. Full type comparisons reject 256. Applications to changed types reject 39 more, paired with successful unchanged applications. For the remaining nine, the tests compare expressions after unfolding selected definitions. A timeout would establish none of these mismatches.

The [workflow](../../.github/workflows/latin-rectangle-heights.yml) builds the article and checks the proof from the exact source ZIP. The [archive checker](verification/audit_exact_archive.py) compares the files with the Git revision and matches the referee evidence with the modules, declaration counts and statements. The [receipt checks](verification/receipt_controls.py) test the individual proof logs. The 12-page PDF has SHA-256 digest `d4785eba9db5c551289a0dccbf916dd0cf493baaf34e1ad75e16325957c6905b`.

### Contributions and review

Troy Valiyaparampil directed the research and set the verification standards. OpenAI Codex developed the proofs, wrote the Lean formalization and checking programs, ran the checks and drafted the paper. Separate AI readers in the same model family examined the argument, examples, statement coverage and verification procedure. Gemini Neon reviewed the mathematics, exposition and layout. No independent human mathematical review or journal peer review is recorded.

[Project AI disclosure](../../AI_DISCLOSURE.md) · [Licensing](../../LICENSING.md)
