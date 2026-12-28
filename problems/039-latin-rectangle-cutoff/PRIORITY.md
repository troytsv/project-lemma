# How the height threshold relates to earlier work

## When can the total error be small?

[Li and Ganesh, §10(4)](https://arxiv.org/abs/2611.06003v1) ask how imbalance changes as the height of a Latin rectangle grows. For each pair of symbols, take the difference between their total distance and the average. The quantity here is the sum of the absolute values of these differences.

Several earlier results explain why the constant $6/\pi^2$ occurs.

* [Ma and Zhang, Theorem 1](https://doi.org/10.5281/zenodo.24637833) use cosine weights for a necessary condition on the dimensions of a perfectly balanced rectangle. The [Omega Institute proof](https://github.com/the-omega-institute/trureturing/blob/687878cf845802aba2692eeb304cb960d1306431/D5/S3/Combinatorics/Latin/PerfectBalanceDimension.lean#L22-L75) contains the cut identity.
* [Abdul-Hadi's cosine argument](https://github.com/nazeeh111/open-mathematics/blob/9e370f9007efd167b4b3524d967d9963dfd6dd23/problems/30-latin-square-imbalance/paper/parts/separation.tex#L30-L50) bounds the total for general rectangles. It implies that imbalance $o(n^3)$ at width $n$ requires height at least $(6/\pi^2-o(1))n$.
* [Project Lemma 036](https://github.com/troytsv/project-lemma/releases/tag/latin-rectangle-heights-v1.0.0) uses the signed estimate from [010](https://github.com/troytsv/project-lemma/releases/tag/latin-rectangle-imbalance-v1.0.4). Theorem 1 gives uniform cubic order below the threshold. Proposition 4 supplies a cubic upper bound up to every fixed fraction of the width below one.

## Two rankings at the same dimensions

Abdul-Hadi's [torus construction](https://github.com/nazeeh111/open-mathematics/blob/739a6a51775818b2022f0d1b6c2b00ebc23e86fa/problems/30-latin-square-imbalance/phases/torus.tex#L119-L144) uses primitive directions and a triangular fold. His [block model (Proposition 5.1)](https://github.com/nazeeh111/open-mathematics/blob/739a6a51775818b2022f0d1b6c2b00ebc23e86fa/problems/30-latin-square-imbalance/phases/blocks.tex#L43-L101) has the same threshold as an infimum for a maximum-error condition. His calculation also gives a lower bound on the sum of absolute errors for that ordering.

For primes $p\ge5$, take $12(p-1)$ rows and $16(p-1)$ columns. Section 3 of [the paper](paper/paper.pdf#page=3) identifies the same initial scores in both constructions. With the earlier ordering the imbalance divided by the cube of the width is at least $\frac{15}{64}(1-1/(p-1))$. Changing the ranks and repairing repeated symbols in columns gives Latin rectangles for which that ratio tends to zero.

## Prescribing a height

Theorems 1 and 2 establish sharpness for the total error, including at equality. For each fixed proportion from $6/\pi^2$ up to but excluding one, the construction works along selected widths for both rounding rules. A count of how often a symbol lies between two others controls the effect of deleting symbols while keeping the height. This matters because deleting even one row can cost order $n^3$.

The power estimate requires a proportion strictly above the threshold. The results leave convergence over all widths and the existence of perfect balance at the chosen dimensions undecided.
