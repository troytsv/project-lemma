# Imbalance of Latin Rectangles at Fixed and Growing Height

Imagine seating n people in one row for each of k rounds. Nobody sits in the same seat twice. How close can all pairs come to spending the same total distance apart?

Each round is a permutation. For each unordered pair of people, add their absolute seat differences over the rounds. Subtract k(n+1)/3, take the absolute value and sum over pairs to get the imbalance I. Write A(k,n) for its minimum over legal arrangements. With two rounds and two people the rows `01` and `10` have I = 0.

## What the comparison checks

Start with [Challenge](Lemma036Comparator/Challenge.lean). It imports Mathlib and states three targets. [Solution](Lemma036Comparator/Solution.lean) supplies proofs from the [versioned sources](https://github.com/troytsv/project-lemma/tree/360d8c45718dcd967f3fac0f3852742e07dea4bc/problems/036-latin-rectangle-heights/formal). Each target appears in the [released statements](https://github.com/troytsv/project-lemma/blob/360d8c45718dcd967f3fac0f3852742e07dea4bc/problems/036-latin-rectangle-heights/Statement.lean).

- **Theorem 1.** For 0 < a < 6/π², n ≥ max(9, ⌈3/a⌉) and 2 ≤ k ≤ an, every Latin rectangle has imbalance at least (6/π² − a)n³/12. A minimizing rectangle exists with imbalance at most 2^54 n³. Here positions send a symbol to its column. Taking a = 3/5 covers, for example, every n ≥ 9 and 2 ≤ k ≤ 3n/5.
- **Proposition 4.** For natural k, n, q with k, q ≥ 2 and qk ≤ (q−1)(n−1), there are Latin entry rows with imbalance at most 2^46 q^4 n³. An entry row sends a column to a symbol. Its inverse gives positions. For any fixed 0 < b < 1 choose an integer q > 1/(1−b). Then k ≤ bn suffices once n ≥ (q−1)/(q(1−b)−1). This explains why the upper estimate goes farther than the two-sided estimate.
- **Theorem 2.** For each fixed k ≥ 2 the Latin minimum divided by n³ converges to c in [1/12, 38]. The infimum defining c uses every N ≥ 1 and all k-tuples P of position permutations, without the column condition. Its objective includes k/N. For n ≥ k, f(n) is attained by Latin entry rows and lies between c − k/n and c + k/(2√n) + 2k(k+1)/n. The last comparison uses any Latin width N ≥ k. In that last inequality f(n) ≤ f(N) + k/N + k/(2√n) + 2k(k+1)/n. The infimum is over I(P)/N³ + k/N. In particular the zero score of `01` and `10` cannot force a zero limit.

For displayed rows Bᵢ(j) = 2(j+i) modulo 7, with i = 0, 1, 2 and 0 ≤ j < 7, the correct score is 52. Treating those entries as positions instead gives 44. Taking the inverse row permutations matters.

## Scope and sources

Theorems 1 and 2 and Proposition 4 of Project Lemma 036, version 1.0.0. The targets also include attainment in the uniform range and comparison of any two Latin widths at the same fixed height. Neither optimal constants nor the order at the boundary ratio 6/π² are claimed. Priority is undetermined.

Positions and displayed entries are inverse row permutations. Fin indices start at zero. Imbalance counts unordered pairs once. For Theorem 2 the infimum permits every positive width N, even N < k, and repeated permutations, without a Latin column condition. It includes the correction k/N. The sequence f is specified as a Latin minimum divided by n³ only for n ≥ k. The proof gives an additional finite comparison. Proposition 4 is stated as existence of a Latin witness. The bound for each fixed proportion below one is an elementary consequence. The comparison omits separate rounding, critical floor, construction and slow growth targets. No converse is assumed.

Li and Ganesh asked how the bounds change with height and proved the two-row limit. The lower argument combines the signed estimate in Project Lemma 010 with a direction used by Ma and Zhang for perfect balance. The prior finite median estimate implies the lower constant 1/12. For the upper construction, folded cyclic groups of rows control variation. Matchings repair the columns. The cut identity is also credited to The Omega Institute. The proof of convergence bounds the cost of ties in sampling and the cost of imposing the column condition at the destination. The [source list](formalization.yaml) records the earlier design constructions, the sharper half-height case at special widths, and the specialized two-row work.

## Reading the files

With Lean 4.36.0 and the locked Mathlib revision, run `lake build Lemma036Comparator.Challenge` and `lake build Lemma036Comparator.Solution` separately from this directory. They declare the same names and must be compared in separate environments. The Challenge contains three intentional placeholders. [comparator.json](comparator.json) lists the targets and the permitted axioms `propext`, `Quot.sound` and `Classical.choice`. Building modules alone does not compare them.

The module conversion keeps the original proofs. Flat files now have module headers and public imports. LatinMedian.raw is exposed because it occurs in the public definition of w. The finite-index Hall module by Alena Gusakov, Bhavik Mehta and Kyle Miller keeps its original header and [Apache 2.0 licence](Lemma036/LICENSE). The [repository licence](../../../LICENSE) for the project's own code is MIT. The [paper](https://troytsv.github.io/project-lemma/papers/036/) is CC BY 4.0.

Troy Valiyaparampil directed the research and set the verification standards. OpenAI Codex developed the proofs, wrote the Lean formalization and checking programs, ran the checks and drafted the paper. Gemini Neon reviewed the mathematics and presentation. OpenAI Codex prepared the comparison and its documentation.

The alignment labels describe proofs in the released Lean 4.36.0 development. They do not certify the module conversion. Gemini Neon reviewed the paper. Codex readers also checked the comparison statements and attribution against the released sources. The intentional placeholders in Challenge are excluded from the proof count. AI review and Lean checks do not establish human understanding or independent peer review.
