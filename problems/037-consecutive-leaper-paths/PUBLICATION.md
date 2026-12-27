# Verification record for Problem 037

## Version 1.0.0 · 27 December 2026

Troy Valiyaparampil, [Longest Paths and Cycles of Consecutive Leapers on Thin Rectangles](paper/paper.pdf). Project Lemma 037, preprint. [Citation](CITATION.cff) · [Reader’s guide](README.md) · [Earlier work](PRIORITY.md)

The two maxima count distinct squares. A path with $L$ visits makes $L-1$ moves. A cycle uses one more move to return to its first square. On ten rows the $(3,4)$-leaper can visit 78, 87 and 96 squares on a longest path as the width increases from ten to twelve. For a longest cycle the counts are 76, 86 and 94. The proof covers every integer $r\ge3$ and every width at least $3r+1$.

### Where to check a claim

[Statement.lean](Statement.lean) lists the checked propositions. The [proof guide](formal/README.md) gives the cases of the table, the conventions on coordinates and the dependency checks.

| Claim | Lean proof |
| --- | --- |
| Both maxima in Theorem 1, including the transposed board | [Thin.uniform](formal/Uniform.lean#L38) and the [six exceptions](formal/FirstWidth.lean#L16) |
| Table in the absolute coordinate model on $3r+1$ rows | [Expected](formal/Expected.lean#L10) and [Compare.all](formal/CompareAll.lean#L21) |
| Theorem 2, unique middle jump and departure visit | [Thin.split_lengths](formal/Balance.lean#L78) |
| Realising every directed middle jump with three or more extra columns | [Thin.rectangle_positions](formal/Rectangle.lean#L42) and a [failure at two extra columns](formal/Adverse.lean#L11) |
| Corollary 6, distinct sets of squares, with one common pair of ordered endpoints for paths | [Thin.many_squares](formal/Families.lean#L89) and [squareChoice](formal/FullSpec.lean#L51) |
| Prescribing just the starting colour | [Thin.starting_color](formal/Starting.lean#L89) |

The absolute coordinate formulation uses the same underlying proofs. The constructions in the paper and in Lean can give different lists. On $13\times13$, for example, the printed path starts at $(0,3)$ while the formal family uses $(12,9)$ and $(9,12)$ as its ordered endpoints.

### Reproduction

Extract the complete [source archive](https://github.com/troytsv/project-lemma/releases/tag/consecutive-leaper-paths-v1.0.0). Keep the original layout, including the licence and the shared checkers in `tools/`. Use Python 3.10 or newer and, for the full proof, Git, Lean 4.36.0 and Lake. From the extracted root on Linux, check the [rectangular walks](checks/paths.txt), [square walks](checks/squares.txt) and proof inputs first.

```sh
set -eu
cd problems/037-consecutive-leaper-paths
python3 -I -B -X utf8 checks/check.py
python3 -I -B -X utf8 checks/squarecheck.py
cd formal
python3 -I -B -X utf8 replay.py --sources
python3 -I -B -X utf8 replay.py --examples ../board-readback
```

From that same `formal` directory, fetch the upstream library dependencies and build the entire proof. Choose fresh directories for the example and proof outputs.

```sh
targets=$(python3 -I -B -X utf8 replay.py --cache-modules)
lake exe cache get $targets
lake env python3 -I -B -X utf8 replay.py --preflight
lake env python3 -I -B -X utf8 -u replay.py --output ../proof
```

### What the full audit tests

The [driver](formal/replay.py) checks 15 finite examples and compiles 228 modules from source. It checks 8,706 local kernel declarations with only propositional extensionality, choice and quotient soundness allowed. It compares the [80 propositions](formal/theorem-contracts.json) to both the named theorems and the separate statement file. It also tests rejection of [80 altered propositions](formal/alterations.json).

The [workflow](../../.github/workflows/consecutive-leaper-paths.yml) builds the article and checks the proof from the source ZIP. The [archive check](verification/audit_exact_archive.py) matches that ZIP to the Git revision and the proof report to the exact sources, counts and statements. The [receipt checks](verification/receipt_controls.py) exercise failures on altered records. The 25-page PDF has SHA-256 digest `554eab942ea629589ae60dcc76eb33d892e1727b4b227055c979916b44958108`.

### Contributions and review

Troy Valiyaparampil directed the research and set the verification standards. OpenAI Codex developed the proofs, wrote the Lean formalization and checking programs, ran the checks and drafted the paper. Separate AI readers in the same model family checked the mathematical arguments, examples, statement coverage and verification procedure. Gemini Neon reviewed the mathematics and presentation of a prepublication draft. No independent human mathematical review or journal peer review is recorded.

[Project AI disclosure](../../AI_DISCLOSURE.md) · [Licensing](../../LICENSING.md)
