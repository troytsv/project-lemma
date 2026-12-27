# Verification record for Problem 034

## Version 1.0.1 · 27 December 2026

Troy Valiyaparampil, [PSPACE-Hardness of Chomp on Numerical Semigroups](paper/paper.pdf). Project Lemma 034, preprint. [Citation](CITATION.cff) · [Reader’s guide](README.md) · [Prior work](PRIORITY.md)

Theorem 1 converts an explicitly listed loopless graph into a dense gap word. The two games agree on the first player's outcome. On the constructed word, playing the multiplicity wins exactly when some positive opening wins. The quantifier over openings has no cutoff. The result covers the empty graph, isolated vertices, and repeated or reversed listings of an edge.

### Changes in this edition

The new title states the complexity result. Section 2 distinguishes the interval question treated in Papers 005 and 026. We expanded the parity arguments in Lemmas 6 and 8 and the comparison in §8.2. In §5.2 the scale $R_*$ is a multiple of 1024. The level indices themselves need not be. The verification note now distinguishes the exact number of atoms from the bounds on the type and specifies the graph preprocessing outside Lean. The theorem, formal sources and checking programs are unchanged.

### Scope of verification

The formal construction uses the program and cost definitions in [CostCore](formal/CostCore.lean). One fixed program writes the actual word. Its total charge is bounded by a polynomial in the number of listed vertices plus edges. [CostTrace](formal/CostTrace.lean) also bounds polynomial charges on its individual calls. Indexing the explicit vertex list, handling malformed graph encodings, the interpretation by ordinary sequential bit operations in §9 and the use of [Schaefer's Theorem 3.2](https://doi.org/10.1016/0022-0000%2878%2990045-4) are mathematical arguments outside Lean.

Together these give PSPACE-hardness for the unrestricted winner decision on explicit gap tables. The paper supplies no general PSPACE upper bound or algorithm for finding a winning move in polynomial time. The length bound assumes that isolated vertices too are listed explicitly.

### Statements and dependencies

[Statement.lean](Statement.lean) gives the inspected propositions. The [60-entry inventory](formal/theorem-contracts.json) identifies the exact Lean declaration for each. The left column follows the printed paper. In the right column, each identifier is a key in the inventory.

| Result | Checks |
| --- | --- |
| Theorem 1, graph input and the original games | `explicit-reduction`, `number-chomp`, `even-gap-words`, `edge-list`, `source-move`, `target-move`, `finite-after-opening`, `opening-test` |
| Example 2, openings 4 and 5 | `smallest-opening` |
| Lemma 3 and the forced switch in §3 | `graph-to-coins`, `forced-switch` |
| Lemmas 5–7, the common row and nine auxiliary targets in the realized board | `common-row`, `auxiliary-replies`, `auxiliary-rows`, `touch-row`, `touch-target`, `one-group-even` |
| Lemma 8, including removal of any isolated row | `board-to-parity`, `isolated-reply`, `board-dichotomy`, `arbitrary-isolate` |
| §5, arithmetic realization | `scale-formula`, `positive-scale`, `distinct-name-existence`, `target-width`, `panel-room`, `label-specification`, `omitted-term`, `layout-assumptions` |
| §6, the paired tail and both orders of the lower exchanges | `answer-high-openings`, `second-deletion`, `short-replies`, `all-openings-transfer` |
| Lemmas 9 and 10, §§7–8 | `composite-omissions`, `robust-rows`, `five-widths` |
| §§5–9, identification with the two games and the concluding counts | `abstract-winners`, `all-even-multiplicities`, `unrestricted-physical`, `prescribed-physical`, `exact-shape` |
| §9, size, encoding and the two graphs of Example 4 | `table-width`, `polynomial-bound`, `computed-bit`, `decoder`, `length`, `canonical-decoding`, `literal-unrestricted`, `two-graphs` |
| §9, polynomial charge on the explicit input | `cost-volume`, `cost-names`, `cost-cells`, `cost-blocks`, `cost-address`, `cost-membership`, `cost-word`, `cost-time`, `cost-shift`, `cost-calls`, `cost-pricing` |

### Reproduction

Extract the full `number-chomp-v1.0.1` source ZIP. With Lean 4.36.0 and Python 3.11 or later on the path, run these commands from `problems/034-number-chomp`.

```sh
python3 -B verification/verify.py
(cd formal && python3 -u -B replay.py)
```

The [small-game checks](verification/README.md) use integer positions and graph moves. Among the controls, changing the last gap bit in Example 2 changes the outcome of opening 5. The [formal replay](formal/README.md) rebuilds the proof from source, audits dependencies and tests every statement against an altered version. A rejection must occur at the intended comparison.

The clean build of the unchanged sources for v1.0.0 compiled 179 proof modules. The axiom audit covered 3,978 declarations. All 60 statements matched and all 60 altered statements failed the specified comparisons. A separate kernel replay checked 3,216 declarations in the dependency closure of the results, including 2,380 theorems. The large gap words are handled symbolically.

The [verification workflow](../../.github/workflows/number-chomp.yml) separates the game checks, the manuscript build and the proof replay. The [archive check](verification/audit_exact_archive.py) compares the candidate files with the selected Git revision. The PDF has 18 pages. Its SHA-256 digest is `78bfb452409e854270025ab6b5b8cdf0cef02e4c1eff608266f8b3ecffd900d8`.

### Review and authorship

Troy Valiyaparampil directed the research and set the verification standards. OpenAI Codex developed the proofs, formalization and checking programs, ran the checks and drafted the paper. Separate AI reviews within the same model family examined the reduction, polynomial charge, examples, references and rendered pages. Gemini Neon reviewed the mathematics, exposition and page layout. No independent human mathematical review or peer review is recorded.

### Release checks

[Version 1.0.1](https://github.com/troytsv/project-lemma/releases/tag/number-chomp-v1.0.1) was published at `b7ccb43e7fccdee978743e1d7c8420664664981d` on 27 December 2026. The [clean replay](https://github.com/troytsv/project-lemma/actions/runs/52046233063/attempts/1) passed the game checks, manuscript build and proof audits. It rebuilt all 179 modules, checked 3,978 declarations and verified the 60 exact statements and their negative controls. The [tagged statement inventory](https://github.com/troytsv/project-lemma/actions/runs/52046911420/attempts/1) passed.

The uploaded files matched the hosted build and a local reproduction with Python 3.12. An anonymous download check matched the PDF and all 369 archive entries against Git. The source ZIP has SHA-256 digest `dfcdfdc95a2d7122da4bce014e9583171d22dee66b0a219f46ed10318b1b9f4a`. The [checksum file](https://github.com/troytsv/project-lemma/releases/download/number-chomp-v1.0.1/SHA256SUMS.txt) has digest `91c9e38d0c3a3f85b52736a1befa9fe23d4962a8c13a873a3cba9483a330f707`. See the [release receipt](../../editions/receipts/034-number-chomp/v1.0.1.github.release/outcome.json).

## Version 1.0.0 · 26 December 2026

The original paper was titled [From Node Kayles to Chomp on numerical semigroups](https://github.com/troytsv/project-lemma/releases/download/number-chomp-v1.0.0/number-chomp-v1.0.0.pdf). Its PDF has SHA-256 digest `e023a2aaf8cb86b6919b9072cd1358d9ec0dffea2fba9948fdd0958083067fff`.

### Release and checksums

[Version 1.0.0](https://github.com/troytsv/project-lemma/releases/tag/number-chomp-v1.0.0) was published on 26 December 2026 at `8bbe04f4cb7d9d3731469e6188f18ae8927c1881`. The [verification run](https://github.com/troytsv/project-lemma/actions/runs/51977883296/attempts/1) passed the independent game checks, manuscript build and clean Lean replay. The [main](https://github.com/troytsv/project-lemma/actions/runs/51977883316) and [tag](https://github.com/troytsv/project-lemma/actions/runs/51978563720) statement inventories passed.

The public upload was checked anonymously against the tag and all 367 archive entries. The local and hosted builds produced identical release files. The source ZIP has SHA-256 digest `4410cb17d97be9deaa6c744c918878bc15ac622a83de4a39c40b379da4b8e52d`. The [checksum file](https://github.com/troytsv/project-lemma/releases/download/number-chomp-v1.0.0/SHA256SUMS.txt) has digest `aab3eaae397ae2cda2a45efed45ce0a6a0223daff28e30973ef38dc3d152a0e9`. See the [release receipt](../../editions/receipts/034-number-chomp/v1.0.0.github.release/outcome.json).

[Project AI disclosure](../../AI_DISCLOSURE.md) · [Licensing](../../LICENSING.md)
