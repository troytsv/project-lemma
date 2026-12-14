# Latin rectangle imbalance

In a Latin rectangle, each of the k rows is a permutation of n symbols. A symbol cannot appear twice in one column. For each pair of different symbols, sum their column distances across the rows. How close can all these sums be to the same target?

Write I for the sum, over unordered symbol pairs, of the absolute differences between their distance sums and k(n+1)/3. [Paper 010](https://troytsv.github.io/project-lemma/papers/010/paper.pdf) proves

    12 I ≥ n³ − n − 2kn(n+1)        (k ≥ 1).

Consequently every fixed positive height has a lower bound of 1/12 on the limit inferior of minimum I divided by n³. The estimate improves the earlier row-dependent bounds of [Li and Ganesh, Theorem 5 and Remark 7](https://arxiv.org/html/2611.06003v1#S7) for k ≥ 2. [Paper 011](https://troytsv.github.io/project-lemma/papers/011/) subsequently strengthens the two-row estimate. No optimality claim is made for 1/12.

**Why the estimate works.** Assign signs to symbols by which side of the median they occupy in the first row. Give the middle symbol weight zero for odd n. The weights sum to zero and have magnitude at most one. The negative weighted sum of ordered pair distances in any row equals twice the sum of squared prefix weights over cuts. Thus other rows cannot cancel the contribution from the first row. Its value is at least (n³ − n)/6. Subtracting the target on all ordered pairs costs at most n times the target on the diagonal. The off-diagonal contribution is at most 2I. Combining the bounds gives the displayed inequality.

[TrureTuring](https://github.com/the-omega-institute/trureturing/blob/687878cf845802aba2692eeb304cb960d1306431/D5/S3/Combinatorics/Latin/PerfectBalanceDimension.lean#L22-L75) previously used the cut identity to study perfect balance. The contribution here is the bounded median weighting, its evaluation and the quantitative estimates. The cut identity was proved separately in this development. [Background and search limits](https://github.com/troytsv/project-lemma/blob/a7c26300fd39412d0680d2f9af8941a2a9190a9f/problems/010-latin-rectangle-imbalance/solution/PRIORITY.md)

**Formal statement.** In the [Challenge](Latin010Comparator/Challenge.lean), p i u gives the column occupied by symbol u in row i. Each p i is a permutation and each map i ↦ p i u is injective. The sum counts u < v exactly once. Theorem 1 is the finite inequality. Theorem 2 supplies a common width threshold for every rectangle at the chosen height and every fixed positive rational tolerance. Rational density gives the real limit-inferior consequence.

**Verification.** Run Lake with the pinned Lean 4.36.0 toolchain from this directory. Run `lake exe cache get` once dependencies are available, then `lake build Latin010Comparator.Challenge Latin010Comparator.Solution`. The statement exercises have intentional placeholders. The [Solution](Latin010Comparator/Solution.lean) uses the four substantive [proof modules](Latin010) inside this snapshot. The two sides are compiled independently. The [comparison file](comparator.json) names the two results to check.

Troy Valiyaparampil directed the investigation. OpenAI Codex systems helped select the problem, reviewed prior work, developed the arguments, formalized them, drafted the paper and prepared this port. See the [metadata](formalization.yaml) for source and review details.
