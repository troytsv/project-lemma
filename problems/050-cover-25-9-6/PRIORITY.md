# Earlier bounds for $C(25,9,6)$

The covering number $C(25,9,6)$ is the least number of nine-subsets of a 25-set needed to contain every six-subset.

## Where 2,112 comes from

Daniel Horsley and Rakhi Singh, [New lower bounds for $t$-coverings](https://doi.org/10.1002/jcd.21591), *Journal of Combinatorial Designs* **26** (2018), no. 8, 369–386, give the earlier bound. [Table 3 of the preprint](https://arxiv.org/pdf/1706.06825v2#page=17) identifies the parameters. Find 25 in the row $k=9$ under $t=6$, $s=3$. The numerical bound follows from [Theorem 18(a)](https://arxiv.org/pdf/1706.06825v2#page=12) at index one.

Write $b_i$ for a lower bound on the number of blocks containing a fixed $i$-set. Starting with $b_6=1$, successive point reductions give $b_5=5$, $b_4=21$ and $b_3=77$. There are 2,300 triples and each block contains 84.

In the notation of [Lemma 3](https://arxiv.org/pdf/1706.06825v2#page=4) and [Lemma 13](https://arxiv.org/pdf/1706.06825v2#page=10), we have $b_3 < 84$ and $d=0 < a_3=28$. Theorem 18(a) gives $\alpha=1$ and $\beta=5/28$. Substitution gives

$$
\left\lceil\frac{2300\bigl(77(\alpha-\beta)+\alpha\bigr)}
 {1+84(\alpha-\beta)}\right\rceil
=\left\lceil 2111+\frac1{14}\right\rceil=2112.
$$

Daniel Gordon's [La Jolla Coverings Repository, version 1.2.1](https://zenodo.org/records/24119701), archived in November 2026, gives the same lower bound in `coverdata.json`. This comparison refers to that fixed edition.

## What gives the extra 101 blocks?

[Theorem 1](paper/paper.pdf#page=1) proves $C(25,9,6)\ge 2213$. Both bounds allow a block to occur more than once, counting each occurrence.

The proof in this paper uses products of coordinate differences from [Filmus, Definition 2.2](https://arxiv.org/pdf/1406.0142v2#page=4). The calculation in [`Hodge.trace_le`](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/GaussianModel/RationalPoints/Duality/BesselInequality.lean#L24-L33) suggested the choice of test in Section 4. The paper derives its estimates directly.

The key step is to compare the resulting global estimate with what the links of five-sets can pay collectively. The [five requests in Table 4](GUIDE.md#five-requests-at-one-link) show why even a charge divided between two links can still overload one label.

The result does not establish that 2,213 blocks suffice. We make no claim of historical priority or of a current record.
