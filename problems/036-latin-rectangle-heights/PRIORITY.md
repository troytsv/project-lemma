# Relation to the literature

## How large can the height be?

[Díaz, Le Bras and Gomes](https://www.cs.cornell.edu/gomes/pdf/2017_diaz_cpaior_balance.pdf) study Latin rectangles with the same total distance for every pair. [Li and Ganesh](https://arxiv.org/pdf/2611.06003v1#page=17) ask in §10(4) how the imbalance bounds behave as the height increases. Their Theorem 5 gives cubic order at fixed height. Their Proposition 6 and Remark 7 yield an upper estimate with a coefficient growing on the scale of the square root of the height.

The upper construction here gives one coefficient for every height up to any prescribed fraction of the width below one. More precisely, for integers $k,q\ge2$ and $qk\le(q-1)(n-1)$ it gives $A(k,n)\le2^{46}q^4n^3$. The new ingredient is the combination of a bound on the variance within a group of rows and a local repair whose total effect on pair distances can be estimated with signs.

[Ma and Zhang, Theorem 1](https://doi.org/10.5281/zenodo.24637833) already identify $6/\pi^2$ in a necessary dimension bound for perfect balance. Proposition 3 applies their extremal direction to the signed estimate of [Project Lemma 010](https://github.com/troytsv/project-lemma/releases/tag/latin-rectangle-imbalance-v1.0.4). The cut identity is also in the [TrureTuring proof](https://github.com/the-omega-institute/trureturing/blob/687878cf845802aba2692eeb304cb960d1306431/D5/S3/Combinatorics/Latin/PerfectBalanceDimension.lean#L22-L75). The resulting positive cubic coefficient holds up to every fixed proportion below $6/\pi^2$. The order at the endpoint does not follow from this argument.

## How much follows from existing designs?

The fold uses the [Williams transformation](https://doi.org/10.1071/CH9490149) and its modification in [Wang, Xiao and Xu, equations (2.1)–(2.2)](https://doi.org/10.1214/17-AOS1674). [Yuan, Yin, Xu and Liu, Algorithm 1 and Corollary 2](https://www3.stat.sinica.edu.tw/statistica/oldpdf/A35n112.pdf) give a particularly close comparison. A design point is a symbol and a coordinate is a row. At height $n/2$ and widths $n\ge4$ that are powers of two or one less than a prime, the design gives Latin columns and minimum distance at least $n^2/6$. Since the mean is $n(n+1)/6$, each deficit is at most $n/6$. The total excess equals the total deficit, so this already gives $I\le n^2(n-1)/6$.

Theorem 1 gives a common estimate at every width in its stated range, including for instance all widths $5t$ at height $3t$ with $t\ge2$. The general upper constant is much larger than the one available for those special designs.

## Does the normalized minimum converge?

[Li and Ganesh, Proposition 10](https://arxiv.org/pdf/2611.06003v1#page=12) prove convergence for two rows and identify the limit using permutons. [Borga and Lin, Propositions 2.6–2.7](https://arxiv.org/pdf/2412.19730v3#page=18) use sampled ranks to approximate higher-dimensional permutons. Theorem 2 compares finite widths for every fixed height. Its error includes the cost of enforcing the column condition. Repeated draws matter even when the source rows have score zero.

The bound $L_k\ge1/12$ follows from the earlier finite inequality in 010. [Project Lemma 011](https://github.com/troytsv/project-lemma/releases/tag/two-row-latin-imbalance-v3.0.5) gives sharper numerical bounds for two rows. The new comparison gives an infimum over finite lists of unrestricted permutations and an error that tends to zero even when $k=o(\sqrt n)$.

## Scope of the comparison

The literature comparison through 27 December 2026 included the spatial balance, experimental design and permutation limit results above. The searches did not identify an earlier statement of the full uniform range or of the same quantitative finite comparison. The searches were incomplete and establish no claim of priority.
