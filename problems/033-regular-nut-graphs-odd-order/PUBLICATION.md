# Verification record for Problem 033

## Version 1.0.0 · 21 December 2026

**Troy Valiyaparampil.** [Regular Nut Graphs of Odd Order with Two Vertex Orbits and Three Edge Orbits](paper/paper.pdf). Project Lemma 033, preprint. [Citation](CITATION.cff) · [Reproduction guide](checks/README.md) · [Prior work](PRIORITY.md)

For almost every odd order, the least possible common degree is twice its least prime factor. Throughout, a nut graph must have two vertex orbits and three undirected edge orbits under its full automorphism group. The sample consists of the first $X$ positive odd integers as $X$ tends to infinity. Theorem 1 counts distinct degrees separately from isomorphism classes at each degree. The common quadratic constant may depend on the allowed fraction of exceptions. Theorem 2 gives the complete odd-order criterion through degree eight. These statements do not decide existence at every order in Conjecture 24.

## Statements and dependencies

[Statement.lean](Statement.lean) gives the precise propositions. The [inventory](formal/theorem-contracts.json) identifies each proof declaration. The [independent specification](formal/NutDegreeSpec.lean) defines the real kernel, the full orbit equivalences, degree, pairwise nonisomorphism and sampling conditions. The table includes specialized consequences and intermediate comparisons.

| Manuscript claim or supporting step | Proof file | Statement IDs |
| --- | --- | --- |
| Theorem 1 and the subquadratic consequence | [Law](formal/NutDegreeLaw.lean) | `simultaneous`, `subquadratic` |
| Section 2, divisor condition and minimum bound | [Typical](formal/NutDegreeTypical.lean) | `necessary`, `minimum-bound` |
| Theorem 2 and the mixed edge obstruction | [Grid](formal/NutDegreeGrid.lean) | `no-diagonal`, `odd-grid`, `through-eight` |
| Theorem 4, the subgroup of allowed first steps | [Fourier](formal/NutDegreeFourier.lean) | `label-block` |
| Theorem 4, kernel test, orbits and recovery | [Slopes](formal/NutDegreeSlopes.lean) | `test-two`, `witness-two`, `recover-two` |
| Theorem 4, counts and lower bounds | [Counting](formal/NutDegreeCounting.lean) | `two-coordinates`, `lower-unlifted` |
| Example 5 and the construction at order $289r$ | [Law](formal/NutDegreeLaw.lean) | `seventeen-count`, `seventeen-square`, `order-1445` |
| Theorem 6, cosets of multipliers | [Slopes](formal/NutDegreeSlopes.lean) | `field-steps` |
| Theorem 6, exact kernel condition | [Parameters](formal/NutDegreeParameters.lean) | `test-three` |
| Theorem 6, full witness and recovery | [Lifts](formal/NutDegreeLifts.lean) | `witness-three`, `recover-three` |
| Theorem 6, counts and lower bounds | [Counting](formal/NutDegreeCounting.lean) | `three-coordinates`, `lower-lifted` |
| Lemma 7, permitted pairs and both estimates | [Parameters](formal/NutDegreeParameters.lean) | `slope-count`, `slope-bound`, `fortieth` |
| Lemma 8, reciprocal prime supply, and §6, many degrees | [Counting](formal/NutDegreeCounting.lean) | `prime-supply`, `many-degrees` |
| Section 6, prescriptions, minimum, existence and multiples | [Typical](formal/NutDegreeTypical.lean) | `horizons`, `least-degree`, `odd-orders`, `fixed-multiple` |
| Corollary 3, degrees and their frequencies | [Typical](formal/NutDegreeTypical.lean) | `degree-list`, `degree-density` |
| Corollary 3, minimum distribution and prime multiples | [Law](formal/NutDegreeLaw.lean) | `least-almost`, `minimum-tail`, `minimum-distribution`, `prime-multiples` |
| Degree 34 along odd multiples of 17 | [Law](formal/NutDegreeLaw.lean) | `seventeen-family`, `seventeen-minimum` |
| Theorem 9 and Example 10 | [Law](formal/NutDegreeLaw.lean) | `finite-patterns`, `consecutive-odds` |

[Boards](formal/NutDegreeBoards.lean) supplies the graph and orbit machinery. [Fourier](formal/NutDegreeFourier.lean) builds on Boards. Slopes imports Fourier. Grid and Lifts each import Slopes. Parameters imports Lifts, and Counting imports Parameters. Typical joins Counting and Grid. Law imports Typical. The proof includes the required graph lemmas from the earlier constructions. It uses no compiled results from other Project Lemma papers.

The two step parameters determine distinct classes for fixed auxiliary data. Their exact count within each construction is a lower bound on the total at the specified order and degree. Existence almost everywhere for degree 34 on odd multiples of seventeen follows by positivity of the multiplicity bound. The exact limit $384/1001$ for degree 34 being least there has its own statement.

## Verification procedure

The clean replay uses Lean 4.36.0 and the [pinned libraries](formal/lake-manifest.json). Every project module is rebuilt from the source ZIP in a fresh directory. The complete declaration audit permits only `Classical.choice`, `Quot.sound` and `propext`. The replay compares all 41 theorem types to the statement sheet and inventory. It also requires every [altered statement](formal/changed-types.json) to fail for the specified reason.

The separate graph checks cover nine positive examples and three rejected choices. The PDF checks include both text readers and a reading of the edges in Figure 1. See the reproduction guide for commands. Other AI readers from the same model family checked the argument in a prepublication draft and the specifications. This is an AI-assisted preprint without independent human peer review.

## Release verification

[Version 1.0.0](https://github.com/troytsv/project-lemma/releases/tag/regular-nut-graphs-odd-order-v1.0.0) appeared on GitHub on 22 December 2026 UTC. The manuscript is dated 21 December 2026. The [verification workflow](https://github.com/troytsv/project-lemma/blob/3cf1577a35c2fef83747850deab053aadf9336ac/.github/workflows/regular-nut-graphs-odd-order.yml) [passed on its first attempt](https://github.com/troytsv/project-lemma/actions/runs/50956068930/attempts/1) at [`3cf1577a35c2`](https://github.com/troytsv/project-lemma/commit/3cf1577a35c2fef83747850deab053aadf9336ac). The separate checks of the statement inventories on [main](https://github.com/troytsv/project-lemma/actions/runs/50956069564/attempts/1) and on [the tag](https://github.com/troytsv/project-lemma/actions/runs/50956830247/attempts/1) passed.

- The [graph and reader checks](https://github.com/troytsv/project-lemma/actions/runs/50956068930/job/157306961814) confirmed the examples, the arithmetic, the figure and the printed statements. The [manuscript job](https://github.com/troytsv/project-lemma/actions/runs/50956068930/job/157307108275) rebuilt the paper and bibliography.
- The [Lean job](https://github.com/troytsv/project-lemma/actions/runs/50956068930/job/157307833734) rebuilt all ten project modules from the exact source ZIP, audited 1,098 kernel declarations, confirmed all 41 theorem types and rejected the 41 altered types at the intended comparisons.
- The [archive verifier](checks/audit_exact_archive.py) matched all 184 members to the tagged Git tree and checked that the proof record identifies the ZIP. All three anonymous downloads matched the draft files and the verified build byte for byte. [Delivery record](../../editions/receipts/033-regular-nut-graphs-odd-order/v1.0.0.github.release/outcome.json)

| Download | SHA-256 |
| --- | --- |
| [Paper](https://github.com/troytsv/project-lemma/releases/download/regular-nut-graphs-odd-order-v1.0.0/regular-nut-graphs-odd-order-v1.0.0.pdf) | `477db9b5875dabe796a15fbd23b1978fff62c5e54f720c3f2ea5c2bd409ca375` |
| [Source archive](https://github.com/troytsv/project-lemma/releases/download/regular-nut-graphs-odd-order-v1.0.0/regular-nut-graphs-odd-order-v1.0.0-sources.zip) | `06a32d464b744bd2d1d62285dbfcb5fd7790a6400dadf7a2f5ea01d4c663b527` |
| [Checksums](https://github.com/troytsv/project-lemma/releases/download/regular-nut-graphs-odd-order-v1.0.0/SHA256SUMS.txt) | `c721e02a8fadd2bd48ec0e702a1957a01b09875f265b00580e3b9efca492cc2e` |

[Contributions, p. 11](paper/paper.pdf#page=11) · [AI disclosure](../../AI_DISCLOSURE.md) · [Licensing](../../LICENSING.md)
