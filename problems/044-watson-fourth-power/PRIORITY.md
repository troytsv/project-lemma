# What changes at the fourth power

**044 · 31 December 2026** · [Manuscript](paper/paper.tex) · [Verification](PUBLICATION.md)

The claim concerns Watson's full five-row, six-column matrix. The paper gives an explicit rule for 609 rectangles at the fourth power, the exact minimum in a specified class of partitions at every length from two onward, and a partition into 2,821 rectangles at the fifth power. The earlier disproof belongs to Obuchi. No claim of priority is made for the bound.

## Which results are used

| Source | Established result and use here |
| --- | --- |
| Thomas Watson, [proof of Theorem 1.2(2)](https://cjtcs.cs.uchicago.edu/articles/2016/2/cj16-02.pdf#page=9), [Conjecture 4.1](https://cjtcs.cs.uchicago.edu/articles/2016/2/cj16-02.pdf#page=11), 2016 | The displayed matrix has binary rank five. Watson asked whether its powers always have binary rank $5^k$. Only the inference about the first failure uses his lower bound at one. |
| Yuki Obuchi, [proof at revision 5d340e8](https://github.com/ObuchiYuki/watson-binary-rank/blob/5d340e84ce4b79fcd627d7a8c20f739b0e9ab493/PROOF.md), Theorems 1 and 4 and Corollary 5, 2026 | Face representatives for the transposed incidence matrix, failure for every $k\ge33$ and asymptotic growth rate four. The explicit fourth-power partition uses the same geometric interpretation of a wildcard. |
| Naoto Nishida, [Theorem 2](https://arxiv.org/html/2612.00585v1#S2), [Theorem 3](https://arxiv.org/pdf/2612.00585v1#page=4) and [verification details](https://arxiv.org/pdf/2612.00585v1#page=7), 2026 | Failure for every $k\ge27$ and binary rank 25 for the square. The latter uses a computational refutation of a partition into at most 24 rectangles. We cite Nishida's check and did not rerun it. |
| Kun Wang, [Theorem 1.2 and Lemma 2.1(2)](https://arxiv.org/html/2612.44334v1), 2026 | On four letters, a family of words at mutual distances two and four has size at most sixteen at lengths four and five. At length four the omitted code here is Wang's paired code. |
| Satyanarayana V. Lokam, [spectral bound](https://doi.org/10.1006/jcss.2001.1786), 2001, and Ronald de Wolf, [Theorem 1](https://arxiv.org/pdf/quant-ph/0505188v2#page=5), 2006 | Lokam's rank bound on submatrices of a Hadamard matrix gives the bound on permanently signed words. Section 3 proves the needed special case directly. |

In particular, Nishida reports checking the refutation by a forward RUP checker, with further controls. We do not attribute a `drat-trim` run to that work. The disproof, the location of the first failure and the fourth-power construction have different dependencies. The construction works directly from the entries. The base rank and square result restrict the remaining possibilities for the first failure to three and four.

## The closest comparison

Transposition exchanges the sides of every rectangle and commutes with Kronecker powers. Obuchi puts the edge words on the row side. We use Watson's orientation. The numerical bound of Obuchi's Theorem 1 charges $4^k$ possible words per distinct representative set. At power four the five possible numbers of free positions require sets of sizes $16,8,4,2,1$. Even five such charges exceed 625. This limits that numerical estimate alone.

We apply the face construction only to rows with one wildcard. Choosing the odd words in the bit cube gives one representative per edge. Keeping all other rows separate gives a budget of $5^k-k4^{k-1}+4^k$, equal to 625 at four and 2,869 at five. These are counts for this adaptation. At four, 369 of those labels serve the unchanged rows. The bits for $0$ and $3$ are forced. Omitting the eight even words on those two letters and reserving a label for every other word gives 617 slots in all. That count requires leaving the ordinary rows separate. Eight centers have odd parity everywhere they occur. Putting each of those rows into the rectangle for its full star reduces the count to 609 even with fixed odd parity.

The column-dependent rule excludes all sixteen words $(a,a,b,b)$ without moving an ordinary row. [Credits](CREDITS.md) describes how the constructions arose. Wang's bound concerns omissions. The full-star minimum also accounts for ordinary rows covered by their stars. At five, grouping some rows with two wildcards breaks the restriction, and saves a further sixteen rectangles.

## Search boundary

The comparison as of 31 December 2026 covered the papers above, their references, author repositories, indexed preprints and public work in progress on binary rank, tensor powers and biclique partitions. For Obuchi the [author's README](https://github.com/ObuchiYuki/watson-binary-rank/blob/5d340e84ce4b79fcd627d7a8c20f739b0e9ab493/README.md) identifies [the DOI for all versions](https://doi.org/10.5281/zenodo.24586599). The [Zenodo record for version 1.0.1](https://doi.org/10.5281/zenodo.24586775) is dated 27 November 2026. The [versioned proof](https://github.com/ObuchiYuki/watson-binary-rank/blob/v1.0.1/PROOF.md) and the pinned revision above have identical contents for `PROOF.md` (Git blob `f4b2fe62ffbd0813cd92b7407f47ef97fd5e9ca7`). We checked the version metadata and the proof on GitHub. We did not compare the archived ZIP.

The distinct $5\times5$ problems discussed in [Nishida, Section 1](https://arxiv.org/pdf/2612.00585v1#page=1) do not settle the full matrix. A rectangle partition restricts to fewer columns, but in general it cannot be extended back. Binary rank here counts disjoint rectangles, so Boolean covers, real rank and nonnegative rank answer different questions. The [public cube reduction](https://github.com/lefttosolve2/open-math-agents/blob/3d2ff27351c4d3534047bf0a915e984838e78174/reductions/watson-binary-rank-kronecker-cube.R1.lean) gives an implication. We found no complete answer to the cube, earlier proof of the 609 or 2,821 bounds, or determination of the same restricted minimum in the sources checked. Unindexed work and changes after this check are possible.
