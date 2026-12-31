# Verification record for Paper 047

## Version 1.0.0 · 31 December 2026

[Paper](paper/paper.pdf) · [Contributions](CREDITS.md) · [Prior work](PRIORITY.md) · [Replay instructions](formal/README.md)

## Statement map

[Statement.lean](Statement.lean) lists the propositions. [Paper047](formal/Paper047.lean) gives each one a named adapter. The names in this table are in that namespace.

| Manuscript | Checked claims | Interpretation |
| --- | --- | --- |
| Section 2, Lemma 2 | `link`, `inherit`, `count`, `hole`, `opposite` | A zero face with all its one-point deletions supported forces at least $t(t+1)$ total weight. |
| Theorem 1, existence | `extraction`, `criterion`, `subtract`, `decomposition` | A positive admissible table below the threshold contains a full boundary. Repeated subtraction supplies exactly $m$ blocks, with the prescribed multiplicity on every face. |
| Theorem 1, sharpness and (2) | `profile`, `signed`, `boundary`, `failure` | On a block and $t+1$ distinct outside labels the exchange gives a divisible zero-one table with no first block. A separate existence statement uses natural labels. |
| Prescribed loads | `capacities`, `packing` | The resulting block list is the original list followed by the additions. The unit case assumes the complete table has the required divisors and total. |
| Theorem 3 | `upper`, `exchange`, `existence`, `largest` | For $t\ge2$, a supplied system and at least $t+2$ distinct labels, there is an incomplete maximal packing of size $b-t$. Every such packing has size at most $b-t$. |
| Seven-point tests | `six`, `fill`, `reversed`, `five` | One specified six-triple packing extends, reversing a triple can repeat a pair, and the specified five triples have no two-block completion. |

For the $2t+2$ labels in Theorem 1, take two disjoint copies of a set of size $t+1$ in `boundary`. Use the first as the central block and pair its labels with the second for their replacements. The separate `failure` theorem states existence over natural numbers. In the seven-point example, `five` rules out a completion by two triples. The six-cycle in the text and the finite check give the stronger observation that even one addition is impossible.

The formal value of $b$ is the number of blocks in the supplied system. Counting each face once gives $(t+1)b=\binom vt$ on a finite set. The formal proof gives the shortfall inequality by addition, avoiding truncated subtraction. It uses a list of distinct labels of length at least $t+2$ to find a missing block.

The minimum-face formula, the comparison with the support bound for null designs and the binomial conversion use the arguments in the paper. The [finite checks](verification/README.md) enumerate the possible additions in the seven-point example, reproduce the eight-point example and vary the divisibility hypotheses. The proof of the general statement uses no classification or existence theorem for Steiner systems.

## Checks on this edition

The clean replay used Lean 4.36.0 at `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`. The [source inventory](formal/sources.json) has SHA-256 `c2e4a65e73d9f099a820bcc1af9bbbe400772b5af9b0c0a5db448d454d85def7`. The audit covered 267 declarations across eleven proof modules. Replaying the dependencies of 23 roots checked 222 constants, including 180 theorems. All 23 expected types matched. All 23 designated alterations and nine direct incorrect applications failed at the intended checks. The permitted axioms were `propext`, `Classical.choice` and `Quot.sound`.

The four-page PDF has SHA-256 `fbd0789b60e9bf311e94b696a7bf61eb1d8b4b74de04666c059b5e091f47a320`. Gemini Neon and an independent Astra reader reviewed the argument and all four pages. The final editorial changes clarify repeated blocks, the role of divisibility and the comparison with earlier work. This record does not assert human peer review or establish priority.

The [clean build and theorem checks](https://github.com/troytsv/project-lemma/actions/runs/53045747182/attempts/1) and [statement inventory](https://github.com/troytsv/project-lemma/actions/runs/53045747127/attempts/1) passed on the [released revision](https://github.com/troytsv/project-lemma/commit/9a973a68ae48fd24f2086394651dd458307bbee8). The [release](https://github.com/troytsv/project-lemma/releases/tag/small-leaves-v1.0.0) includes the PDF, sources and checksums.
