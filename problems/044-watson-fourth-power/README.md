# 609 rectangles for the fourth Kronecker power of Watson's matrix

**044 · [Read the paper](paper/paper.pdf) · [Manuscript source](paper/paper.tex) · [Proof and check record](PUBLICATION.md) · [Earlier work](PRIORITY.md)**

At the fourth Kronecker power, Watson's matrix has 625 rows and 1,296 columns. Assigning a rectangle to every row uses 625 rectangles. **609 suffice.** A rectangle selects some rows and some columns. All their intersections must be ones. Every one must be selected exactly once.

Let $M$ have rows `111000`, `100110`, `010101`, `001011` and `111111`. For every integer $k\ge4$ the construction gives

$$
\operatorname{br}(M^{\otimes k})\le 609\cdot5^{k-4}<5^k.
$$

The same labels give binary matrices of sizes $5^k\times m$ and $m\times6^k$ with $m=609\cdot5^{k-4}$. Their ordinary product equals the Kronecker power on every entry. An overlapping cover would permit sums larger than one.

## Where the sixteen rectangles go

Name the rows of $M$ by $0,1,2,3,\star$ and its columns by the pairs $01,02,03,12,13,23$ in that order. A vertex accepts an edge containing it, and $\star$ accepts any edge. At power four, keep the 369 rows with zero or at least two stars separate. Replace the other 256 individual rectangles.

For a column of four edges, choose a vertex from each edge. Each vertex has bit zero at the lower end and one at the upper end. The four bits form a corner of a box. Each accepted row with one star has two possible corners, differing at the star. Choosing one parity class always takes one of the two.

The paper chooses the parity to avoid the same sixteen words $(a,a,b,b)$ in every column. Each remaining word serves all four rows obtained by erasing a letter. For instance, in the column $(01,12,02,03)$ the word $0100$ serves $\star100$, $0\star00$, $01\star0$ and $010\star$. Changing the first edge to $02$ sends the four rows to four different words. The table in the paper traces this change.

## When is 609 best possible?

A full star consists of all single erasures of one word. Allow it to include its center, the word itself. Require each remaining rectangle to serve just one row with zero or at least two wildcards. Column sets can be chosen freely, subject to exact coverage. In this class the minimum at length $k\ge2$ is

$$
5^k-k4^{k-1}+4^k-2^k .
$$

The bound counts the words that can keep the same active or inactive status in every column in which they appear. Their signs give a rank-one submatrix of a Hadamard matrix, so at most $2^k$ words can have permanent status.

At length four the formula gives 609. At five it gives 2,837. Put the fourth-power rule on the last four coordinates of rows with a wildcard in the first position and one more wildcard. It replaces 256 single-row rectangles with 240. **2,821 suffice** when those rows can be grouped.

## What follows

[Watson](https://cjtcs.cs.uchicago.edu/articles/2016/2/cj16-02.pdf#page=11) conjectured equality with $5^k$. [Obuchi](https://github.com/ObuchiYuki/watson-binary-rank/blob/5d340e84ce4b79fcd627d7a8c20f739b0e9ab493/PROOF.md) disproved the conjecture. [Nishida](https://arxiv.org/pdf/2612.00585v1#page=4) reports a computer proof that the square needs 25 rectangles. With that input and Watson's base value of five, the first failure is at three or four. The upper bound uses neither prior lower bound. The exact ranks of the cube and fourth power are open here.

The [verification record](PUBLICATION.md) explains the Lean statements and how to repeat the independent check on all 810,000 entries. See [credits](CREDITS.md), the [bibliography](paper/references.bib) and [citation metadata](CITATION.cff).
