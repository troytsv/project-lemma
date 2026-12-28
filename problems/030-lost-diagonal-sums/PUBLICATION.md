# Verification record for Problem 030

## Version 1.0.1 · 28 December 2026

[Paper](https://github.com/troytsv/project-lemma/releases/download/lost-diagonal-sums-v1.0.1/lost-diagonal-sums-v1.0.1.pdf) · [Source archive](https://github.com/troytsv/project-lemma/releases/download/lost-diagonal-sums-v1.0.1/lost-diagonal-sums-v1.0.1-sources.zip) · [Previous edition](https://github.com/troytsv/project-lemma/releases/tag/lost-diagonal-sums-v1.0.0)

[Page 9](https://github.com/troytsv/project-lemma/releases/download/lost-diagonal-sums-v1.0.1/lost-diagonal-sums-v1.0.1.pdf#page=9) explains how to reproduce the seven cyclic maxima in Section 10. The [search](https://github.com/troytsv/project-lemma/blob/lost-diagonal-sums-v1.0.1/problems/030-lost-diagonal-sums/checks/physical.py) tries every admissible continuation. A single greedy pass stops at four points modulo 17 and five modulo 19. The maxima are five and six.

This clarification concerns the historical comparison. The [29 statements](https://github.com/troytsv/project-lemma/blob/lost-diagonal-sums-v1.0.1/problems/030-lost-diagonal-sums/Statement.lean) and [proof sources](https://github.com/troytsv/project-lemma/tree/6e3977e9ad084b50800246c9a60ae8326c55e350/problems/030-lost-diagonal-sums/formal) are unchanged. The [Lean verification](https://github.com/troytsv/project-lemma/actions/runs/50841940741/job/156917504401) is the one from version 1.0.0.

## Version 1.0.0 · 21 December 2026

**Troy Valiyaparampil.** [Lost diagonal sums and reflections in prime fields](paper/paper.pdf). Project Lemma 030, preprint. [Article](https://troytsv.github.io/project-lemma/papers/030/) · [Citation](CITATION.cff) · [Reader’s guide](README.md) · [Proof and reproduction guide](formal/README.md) · [Earlier work](PRIORITY.md)

For two subsets of the field of prime order $p$, let $e$ count the distinct ordinary sums lost when equal summands are forbidden. Write $u$ for the size of the union.

| Result | Scope |
| --- | --- |
| Theorem 1 | For $e\ge5$, $u+2e\le p$. The three ordered equality cases up to a common affine map occur at 19. For $e\ge4$, $3e(e-1)<(e+3)(p-u)$. |
| Theorem 2 | Every progression-free set of $n\ge5$ elements gives at least $3n$ distinct reflections, including the diagonal. The only equality orbit is that of $\{0,1,3,12,14,15\}$ modulo 19. Page 2 proves both directions of the reduction. |
| Corollary 5 | At primes at least five, $u+2e\le p+2$. Table 4 lists all excesses over $p$ with $e\ge3$. |
| Theorem 6 | With $k,n$ the respective sizes, $n\ge3$ and at most $k+n-2$ restricted sums, at least two ordinary sums are missing if $k+2n\le p+1$, if $n\ge6$ and $k+2n\le p+2$, or if $2k+3n+9\le2p$. The inputs may coincide. |

### Checks for this edition

The [verification workflow](../../.github/workflows/lost-diagonal-sums.yml) ran at [`6e3977e9ad08`](https://github.com/troytsv/project-lemma/commit/6e3977e9ad084b50800246c9a60ae8326c55e350). [All three jobs passed](https://github.com/troytsv/project-lemma/actions/runs/50841940741/attempts/1). The statement inventory passed on the [source revision](https://github.com/troytsv/project-lemma/actions/runs/50841940699/attempts/1) and on the [release tag](https://github.com/troytsv/project-lemma/actions/runs/50843438169/attempts/1).

* The [numerical checks](https://github.com/troytsv/project-lemma/actions/runs/50841940741/job/156916123543) counted sums before and after the restriction on the [original sets](checks/physical.py). They checked every ordered pair at primes through seven, all 171 ordered equality pairs in the three affine orbits at 19, and the examples at the endpoint. The [finite reductions](checks/windows.py) reproduce the 196 triples of Table 2 and the ten rows of Table 3.
* The [manuscript build](https://github.com/troytsv/project-lemma/actions/runs/50841940741/job/156916354510) checked the source, references and bibliography with XeLaTeX and BibTeX. [Two PDF readers](paper/readback.py) agreed on the ten-page paper after text normalization. The printed formulas preserve the two-dimensional notation that text extraction flattens.
* The [Lean 4.36.0 replay](https://github.com/troytsv/project-lemma/actions/runs/50841940741/job/156917504401) rebuilt all 35 proof modules from the checked source archive with nine pinned upstream dependencies. The audit covered 805 kernel declarations and matched all 29 exact theorem types to the [statement sheet](Statement.lean) and [inventory](formal/theorem-contracts.json). The only axioms were `Classical.choice`, `Quot.sound` and `propext`. The [29 altered propositions](formal/changed-types.json) each failed at the intended type comparison. The [proof guide](formal/README.md#claim-map) maps the printed results to their checks.

The proof covers arbitrary primes without treating a numerical search as an axiom. The historical comparisons in Section 10 are separate from that proof. A separate AI reader examined the argument, the reverse construction, the boundary cases and the earlier literature. Independent human peer review remains pending. See [Contributions, p. 10](paper/paper.pdf#page=10), [AI disclosure](../../AI_DISCLOSURE.md) and [licensing](../../LICENSING.md).

### Release files

[Release](https://github.com/troytsv/project-lemma/releases/tag/lost-diagonal-sums-v1.0.0) · [Paper](https://github.com/troytsv/project-lemma/releases/download/lost-diagonal-sums-v1.0.0/lost-diagonal-sums-v1.0.0.pdf) · [Source archive](https://github.com/troytsv/project-lemma/releases/download/lost-diagonal-sums-v1.0.0/lost-diagonal-sums-v1.0.0-sources.zip) · [Checksums](https://github.com/troytsv/project-lemma/releases/download/lost-diagonal-sums-v1.0.0/SHA256SUMS.txt) · [Delivery record](../../editions/receipts/030-lost-diagonal-sums/v1.0.0.github.release/outcome.json)

The [archive audit](checks/audit_exact_archive.py) matched all 199 files to the tagged revision. The hosted proof receipt matched the local replay. All three anonymous downloads matched the checked release files byte for byte.

| File | SHA-256 |
| --- | --- |
| Paper | `32ff8edd6d331a937ba659a8ba1d805d06871d7e4104d4a68e70d52dc91b5d60` |
| Source archive | `fff2fdd9d2a5c1b7b41fe24c51e1a599e408a75e7e5dfcea8e77a62882a2a599` |
| Checksum manifest | `ed5aabe67ba4d03eba51c8d10f4acd7e040279ae4c4a160bb4b2d25e9db3451b` |
