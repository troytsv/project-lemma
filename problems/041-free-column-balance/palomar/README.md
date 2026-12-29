# Balancing the free columns

[Theorem 1](https://github.com/troytsv/project-lemma/releases/download/free-column-balance-v1.0.0/free-column-balance-v1.0.0.pdf#page=1)
gives the sharp worst-case number of extra tests. Rows are indexed, so copies count.
A test is legal when its constrained part satisfies a predicate. A suite must
consist of legal tests and cover every pair of values at distinct columns that
can occur together in a single legal test.

## The comparison

For example, if two constrained bits must agree, neither unequal pair is
required. Even when each bit occurs separately, a pair is required only if
a legal row realizes it jointly. With fewer than two columns the pair
condition is vacuous. Fixed values, repeated rows and an empty set of free
columns are allowed. When no valid input exists the upper implication is vacuous.

The [Challenge](Lemma041Comparator/Challenge.lean) defines the model using
only Mathlib imports. It has two intentional proof placeholders. The
[Solution](Lemma041Comparator/Solution.lean) uses the released proofs directly.

* **full_matrix** starts with **any** valid suite of size N ≥ 6. Put
  r = ⌊(N−1)/3⌋ and M = N+r. Retain every constrained tuple and copy the tuples
  at r distinct old indices once each, up to one permutation of the M rows.
  The free bits can change on every row. Each designated free column has
  ⌊M/2⌋ ones including a one at row zero. The designated set is finite.
  The constrained index type and the predicate on it are arbitrary.
  [Source proof](Lemma041/Paper041.lean) at the universes of the
  [released statements](https://github.com/troytsv/project-lemma/blob/75b4972aa387a35bc00a2bac10d8dbfeba9a27b6/problems/041-free-column-balance/Statement.lean).
* **sharp_cost** fixes one free bit and a bit for each edge of the complete
  bipartite graph with parts of sizes a and N−a. Take a = 2 at N = 6 and
  a = r thereafter. Two disjoint edges cannot both be on. For each N ≥ 6
  there is an N-row witness and a transformed M-row witness. Every valid
  suite needs at least N rows. Every balanced valid suite needs at least M,
  even with no copying rule, preferred orientation or first-row requirement.
  [Source proof](Lemma041/FBSharp.lean). The separate
  [graph theorem](Lemma041/TBSharp.lean) also proves reducedness and identifies
  all free columns. These two facts are outside the selected statement pair.

At N = 6, take the six vertex stars of the graph with parts of sizes two
and four. In each test turn on just the edges through its vertex. Set the
free bit to one on the two vertices of the small side. Copy either of those
rows and put one of them first. The new count is three ones out of seven.
The extra test in Figure 1 of the paper also gives three ones, but its
constrained bits are all zero. It illustrates balance alone. Copying a
vertex row exhibits the stronger upper guarantee.

## Reproduction

[Version 1.0.0](https://github.com/troytsv/project-lemma/releases/tag/free-column-balance-v1.0.0)
is the proof source. All 24 modules use the module system here, with public
imports, a public section exposing definitions and the prefix `Lemma041` on
project imports. The declaration bodies and the [dependency lock](lake-manifest.json)
are preserved. The [configuration](comparator.json) names both targets.

Use Lean 4.36.0 with the pinned Mathlib dependencies. In this directory,
build each side separately.

```sh
lake build Lemma041Comparator.Challenge
lake build Lemma041Comparator.Solution
```

The two environments intentionally use the same names. Building each side
alone does not compare their types or verify their allowed axioms.

The only permitted axioms are propositional extensionality, quotient soundness
and classical choice. The upper proof uses a common set of copied rows to
preserve zeros at constrained levels while enlarging free supports. The
extremal examples use intersecting edge sets, which in these bipartite graphs
lie in stars. Neither target reports performance of a testing algorithm.

## Sources and credits

[Serra et al., Conjecture 1](https://arxiv.org/pdf/2607.17083v1#page=21)
motivates the balancing question. The proof uses the symmetric chains of
de Bruijn, van Ebbenhorst Tengbergen and Kruyswijk and Hall's theorem.
[Earlier results](https://github.com/troytsv/project-lemma/blob/75b4972aa387a35bc00a2bac10d8dbfeba9a27b6/problems/041-free-column-balance/PRIORITY.md)
and [formalization metadata](formalization.yaml) give the sources and scope.
We make no claim of priority.

Troy Valiyaparampil directed the research. OpenAI Codex developed the example,
proof, Lean sources, checks, paper and comparison. Gemini Neon and a separate
GPT-6.3 Astra reader reviewed an earlier paper draft. The proof code carries
the [MIT license](../../../LICENSE). The paper and original documentation
carry [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).
