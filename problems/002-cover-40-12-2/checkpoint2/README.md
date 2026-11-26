# Problem 002 · Second research checkpoint

**25 November 2026.** A fifteen-block pair covering on forty points has at most **six** doubled rank-four patterns, and between **twenty and twenty-seven** rank-four points altogether. A rank-four pattern lists the four blocks containing a point. The two nonisomorphic configurations with ten doubled patterns are both impossible. The exact value of C(40,12,2) remains 15 or 16.

## Exhaustive classification and extension

| Exact doubled count | Isomorphism classes of the doubled patterns | Classes excluded | Remaining |
|---:|---:|---|---|
| 11 or more | — | All, by the first checkpoint | None |
| 10 | 2 | Both by integer price certificates | None |
| 9 | 3 | Rows 1–2 by prices, row 3 by affine geometry | None |
| 8 | 3 | Rows 1–2 by branching and prices, row 3 by punctured affine geometry | None |
| 7 | 5 | All five by exact branching on rank-four points | None |
| 6 | 4 | Row 4 by branching, incompatibility and surplus inequalities | Rows 1–3 |
| 5 | 4 | Row 2 by parity, also by prices | Rows 1, 3, 4 |
| 0–4 | — | Further restrictions below | Each count remains open |

A family of ten doubled patterns must contain four patterns through a common block. Outside that block they leave four disjoint triples. The six additional patterns select one coordinate in each triple, and each pair of selections agrees in exactly one position. Of 6,048 labeled six-word sets, just two classes survive permutation of coordinates and relabeling of the patterns. Another program independently enumerated normalized completions and checked isomorphisms directly. A second, dual enumeration handles the families without a four-pattern pencil at lower counts. [Catalogues, proofs and both enumeration algorithms](enumeration/README.md)

For each doubled pattern, the thirty-eight other points have precisely two surplus incidences among its four blocks. Pricing those surpluses alongside the remaining block capacities rules out both ten-pattern classes without branching. In one class the twenty residual points need resources priced at least 120 versus 100 available; in the other they need at least 40 versus 34 available. At nine and eight the last class in each is an affine plane or a punctured affine plane. Projecting the residual points to the twelve affine lines forces too few additional rank-four points. [Certificate interpretation](CERTIFICATES.md) · [Affine proof](affine-audit/README.md)

## Restrictions on every fifteen-block cover

The centered incidence Gram matrix has rank at most fourteen. Its trace forces many pairs of rank-four points to share three blocks when their population is large. These triple intersections form a matching on distinct types. Each such match forces its two unshared blocks to overlap in at least eight higher-rank points; a match involving a doubled type forces ten. Counting these blocks and their remaining rank-four capacity gives the following necessary conditions. [Population proof and finite arithmetic check](low-count/POPULATION.md) · [Gram inequality](low-count/GRAM-BOUND.md)

| Rank-four points | Permitted doubled counts after these tests |
|---:|---|
| 20–24 | 0–6 |
| 25 | 1–6 |
| 26 | 4–6 |
| 27 | 5–6 |

The elementary parity obstruction also applies with zero doubled patterns. An odd collection of k distinct rank-four types whose binary sum is zero and whose types account for h physical points satisfies 40+2h ≤ 8k. In particular no five such types can occur together even once, and a zero-sum seven can include at most one doubled member. [Proof](low-count/PARITY.md) · [Lean arithmetic corollaries and their hypotheses](low-count/Population.lean)

## Construction and broader implications

Thirty-nine single-thread CP-SAT searches used exact pair coverage on restricted rank-four through rank-six pools. Twenty-three pools were infeasible and sixteen runs ended without a decision. None found fifteen blocks. The published sixteen-block upper witness was rechecked against all 780 pairs. The bounds and the unresolved n=4 entry of the C(10n,3n,2) family are as in the [first checkpoint](../family/README.md). [Constructive runs](extension/construct.json)

For disjoint sides of size 16n and 20n and block capacity 12n, the exact cross-cover number is nine when 3 divides n and ten otherwise. Nine blocks require minimum capacity 12n or 12n+1 respectively. An explicit sufficient criterion also proves rigidity for other balanced rectangle grids. The additive-capacity model has prior work in MapReduce, and the area bound and continuous grid analogues predate this project. We did not locate the discrete divisibility result in the primary sources examined. Historical priority remains unsettled. Lean checks nine-block rigidity for arbitrary finite covers; the construction and general grid criterion have ordinary proofs. [Results and original sources](bipartite/SCALED-COVERS.md) · [Lean replay](bipartite/LEAN-REPLAY.md)

## Effort and next decision

The stored search receipts total 262.06 process CPU seconds. Timed Lean runs bring the metered subtotal to 311.39 seconds before independent replays and short probes. Allowing for those and the unmetered iteration, the checkpoint estimate is about six to seven aggregate CPU-minutes against fifteen approved. Elapsed time including reasoning, source audit, verification and consolidation was approximately 24 minutes. [Resource accounting](RESOURCES.md) · [Independent replay](replay.py)

**Continue with a bounded test of the low-duplication cases.** Use the global population table to stratify the search by rank-four population and allow at most seven memberships above the rank-five baseline on the other points. Encode the triple-intersection matching, block degree restrictions and forbidden five-type parity dependencies before searching; try both realizing and certifying the surviving rank-four supports. Start with n=27, for which only d=5,6 remain, and use n=20,d=0 as a control for whether the method transfers. A suggested next gate is ten aggregate CPU-minutes. Continue if it produces a verified cover, eliminates a whole population, or yields a new obstruction reaching the low-duplication control. If it yields only timeouts or isolated support failures, switch to the shortlisted simple 4-(13,6,6) design. The support restrictions proved here give Problem 002 a more specific next experiment than repeating cyclic repairs on the alternative design.

Run `python -B replay.py` from this directory. This checks every catalogue, binds proofs to their catalogue rows, tests all masks directly for the two ten-pattern cases, and rejects two deliberately corrupted certificates. The larger geometry and population arguments are written above their respective finite checks. The exact C(40,12,2) question stays open. This is a local research checkpoint.
