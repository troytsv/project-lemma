# Verification record for Problem 030

## Version 1.0.0 · 21 December 2026

**Troy Valiyaparampil.** [Lost diagonal sums and reflections in prime fields](paper/paper.pdf). Project Lemma 030, preprint. [Citation](CITATION.cff) · [Reader’s guide](README.md) · [Proof and reproduction guide](formal/README.md) · [Earlier work](PRIORITY.md)

For two subsets of the field of prime order $p$, let $e$ count the distinct ordinary sums lost when equal summands are forbidden. Write $u$ for the size of the union.

| Result | Scope |
| --- | --- |
| Theorem 1 | For $e\ge5$, $u+2e\le p$. The three ordered equality cases up to a common affine map occur at 19. For $e\ge4$, $3e(e-1)<(e+3)(p-u)$. |
| Theorem 2 | Every progression-free set of $n\ge5$ elements gives at least $3n$ distinct reflections, including the diagonal. The only equality orbit is that of $\{0,1,3,12,14,15\}$ modulo 19. Page 2 proves both directions of the reduction. |
| Corollary 5 | At primes at least five, $u+2e\le p+2$. Table 4 lists all excesses over $p$ with $e\ge3$. |
| Theorem 6 | With $k,n$ the respective sizes, $n\ge3$ and at most $k+n-2$ restricted sums, at least two ordinary sums are missing if $k+2n\le p+1$, if $n\ge6$ and $k+2n\le p+2$, or if $2k+3n+9\le2p$. The inputs may coincide. |

### Evidence in the source edition

The [statement sheet](Statement.lean) and [inventory](formal/theorem-contracts.json) specify 29 propositions. The [driver](formal/replay.py) builds all 35 modules with Lean 4.36.0 and nine pinned dependencies. The audit compares both sides of each declared type, checks the transitive axioms of the local declarations and rejects [29 altered statements](formal/changed-types.json). Only `propext`, `Classical.choice` and `Quot.sound` are allowed. The [guide](formal/README.md#claim-map) maps the printed results to those checks.

The [direct finite-set checks](checks/physical.py) count sums before and after the restriction, including at the three ordered equality orbits. They test a shift on just one side and the two-sided symmetry $x\mapsto15-x$. The [finite reductions](checks/windows.py) and [PDF checks](paper/readback.py) reconstruct the numerical tables. The formal proof establishes coverage over every prime without importing a search result as an axiom.

A separate AI reader examined the mathematical argument, the range of the claims and competing results. The checks included the reverse construction, the borderline sizes and affine symmetries. Independent human peer review remains pending. The historical comparisons in Section 10 are separate from the Lean proof. See [Contributions, p. 10](paper/paper.pdf#page=10) and the [AI disclosure](../../AI_DISCLOSURE.md).

### Release verification

The source edition fixes the PDF at SHA-256 `32ff8edd6d331a937ba659a8ba1d805d06871d7e4104d4a68e70d52dc91b5d60`. The [verification workflow](../../.github/workflows/lost-diagonal-sums.yml) tests the examples and tables, compiles the manuscript and runs the complete proof from a checked archive. The [archive checker](checks/audit_exact_archive.py) ties the receipt to the exact revision, source ZIP, modules and statement inventory.

At this source revision the release checks are pending. The [current verification record](https://github.com/troytsv/project-lemma/blob/main/problems/030-lost-diagonal-sums/PUBLICATION.md) records subsequent checks and release details.
