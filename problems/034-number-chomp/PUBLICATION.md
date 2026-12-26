# Verification record for Problem 034

## Version 1.0.0 · 26 December 2026

Troy Valiyaparampil, [From Node Kayles to Chomp on numerical semigroups](paper/paper.pdf). Project Lemma 034, preprint. [Citation](CITATION.cff) · [Reader’s guide](README.md) · [Prior work](PRIORITY.md)

Theorem 1 converts an explicitly listed loopless graph into a dense gap word. The two games agree on the first player's outcome. On the constructed word, playing the multiplicity wins exactly when some positive opening wins. The quantifier over openings has no cutoff. The result covers the empty graph, isolated vertices, and repeated or reversed listings of an edge.

### Release and checksums

[Version 1.0.0](https://github.com/troytsv/project-lemma/releases/tag/number-chomp-v1.0.0) was published on 26 December 2026 at `8bbe04f4cb7d9d3731469e6188f18ae8927c1881`. The [verification run](https://github.com/troytsv/project-lemma/actions/runs/51977883296/attempts/1) passed the independent game checks, manuscript build and clean Lean replay. The [main](https://github.com/troytsv/project-lemma/actions/runs/51977883316) and [tag](https://github.com/troytsv/project-lemma/actions/runs/51978563720) statement inventories passed.

The public upload was checked anonymously against the tag and all 367 archive entries. The local and hosted builds produced identical release files. The source ZIP has SHA-256 digest `4410cb17d97be9deaa6c744c918878bc15ac622a83de4a39c40b379da4b8e52d`. The [checksum file](https://github.com/troytsv/project-lemma/releases/download/number-chomp-v1.0.0/SHA256SUMS.txt) has digest `aab3eaae397ae2cda2a45efed45ce0a6a0223daff28e30973ef38dc3d152a0e9`. See the [release receipt](../../editions/receipts/034-number-chomp/v1.0.0.github.release/outcome.json).

### Scope of verification

The formal construction uses the program and cost definitions in [CostCore](formal/CostCore.lean). One fixed program writes the actual word. Its total charge is bounded by a polynomial in the number of listed vertices plus edges. [CostTrace](formal/CostTrace.lean) also bounds polynomial charges on its individual calls. The interpretation by ordinary sequential bit operations in §8 and the use of [Schaefer's Theorem 3.2](https://doi.org/10.1016/0022-0000%2878%2990045-4) are mathematical arguments outside Lean.

Together these give PSPACE-hardness for the unrestricted winner decision on explicit gap tables. The paper supplies no general PSPACE upper bound or algorithm for finding a winning move in polynomial time. The length bound assumes that isolated vertices too are listed explicitly.

### Statements and dependencies

[Statement.lean](Statement.lean) gives the inspected propositions. The [60-entry inventory](formal/theorem-contracts.json) identifies the exact Lean declaration for each. The left column follows the printed paper. In the right column, each identifier is a key in the inventory.

| Result | Checks |
| --- | --- |
| Theorem 1, graph input and the original games | `explicit-reduction`, `number-chomp`, `even-gap-words`, `edge-list`, `source-move`, `target-move`, `finite-after-opening`, `opening-test` |
| Example 2, openings 4 and 5 | `smallest-opening` |
| Lemma 3 and the forced switch in §2 | `graph-to-coins`, `forced-switch` |
| Lemmas 5–7, the common row and nine auxiliary targets in the realized board | `common-row`, `auxiliary-replies`, `auxiliary-rows`, `touch-row`, `touch-target`, `one-group-even` |
| Lemma 8, including removal of any isolated row | `board-to-parity`, `isolated-reply`, `board-dichotomy`, `arbitrary-isolate` |
| §4, arithmetic realization | `scale-formula`, `positive-scale`, `distinct-name-existence`, `target-width`, `panel-room`, `label-specification`, `omitted-term`, `layout-assumptions` |
| §5, the paired tail and both orders of the lower exchanges | `answer-high-openings`, `second-deletion`, `short-replies`, `all-openings-transfer` |
| Lemmas 9 and 10, §§6–7 | `composite-omissions`, `robust-rows`, `five-widths` |
| §§4–8, identification with the two games and the concluding counts | `abstract-winners`, `all-even-multiplicities`, `unrestricted-physical`, `prescribed-physical`, `exact-shape` |
| §8, size, encoding and the two graphs of Example 4 | `table-width`, `polynomial-bound`, `computed-bit`, `decoder`, `length`, `canonical-decoding`, `literal-unrestricted`, `two-graphs` |
| §8, polynomial charge on the explicit input | `cost-volume`, `cost-names`, `cost-cells`, `cost-blocks`, `cost-address`, `cost-membership`, `cost-word`, `cost-time`, `cost-shift`, `cost-calls`, `cost-pricing` |

### Reproduction

Extract the full `number-chomp-v1.0.0` source ZIP. With Lean 4.36.0 and Python 3.11 or later on the path, run these commands from `problems/034-number-chomp`.

```sh
python3 -B verification/verify.py
(cd formal && python3 -u -B replay.py)
```

The [small-game checks](verification/README.md) use integer positions and graph moves. Among the controls, changing the last gap bit in Example 2 changes the outcome of opening 5. The [formal replay](formal/README.md) rebuilds the proof from source, audits dependencies and tests every statement against an altered version. A rejection must occur at the intended comparison.

The clean local build compiled 179 proof modules. The axiom audit covered 3,978 declarations. All 60 statements matched and all 60 altered statements failed the specified comparisons. A separate kernel replay checked 3,216 declarations in the dependency closure of the results, including 2,380 theorems. The large gap words are handled symbolically.

The [verification workflow](../../.github/workflows/number-chomp.yml) separates the game checks, the manuscript build and the proof replay. The [archive check](verification/audit_exact_archive.py) compares the candidate files with the selected Git revision. The PDF has 18 pages. Its SHA-256 digest is `e023a2aaf8cb86b6919b9072cd1358d9ec0dffea2fba9948fdd0958083067fff`.

### Review and authorship

Troy Valiyaparampil directed the research and set the verification standards. OpenAI Codex developed the proofs, formalization and checking programs, ran the checks and drafted the paper. Separate AI reviews within the same model family examined the reduction, polynomial charge, examples, references and rendered pages. No independent human mathematical review or peer review is recorded.

[Project AI disclosure](../../AI_DISCLOSURE.md) · [Licensing](../../LICENSING.md)
