# What is known at the two short lengths?

**Comparison as of 31 December 2026.** The central assertion of [Theorem 1(ii)](paper/paper.tex) concerns a code of length $t+2$ at strength $t\ge3$. Suppose that every column contains a repeated letter. If one word has two positions where its letter is shared, a whole column must be constant. This gives two different finite optimization problems, according to whether one permits a constant column. Comparing their attained maxima yields the residue criterion and the last exception at $q=t^2$. Historical priority remains open.

## The question and the two easy extensions

[Hong-Bin Chen, version 1 of 3 December 2026, §1](https://arxiv.org/html/2612.06173v1#S1) uses a nonempty coalition of **at most** $t$ parents and a strict inequality against each outsider. His Theorem 1 bounds the exponent by $\lceil n/t^2\rceil$. [Section 4](https://arxiv.org/html/2612.06173v1#S4) asks for the upper coefficient and whether the normalized values converge along all integer alphabet sizes. Both lengths here have exponent one in the stated ranges. Our exact sizes give the limit $1+1/t$ in these cases only. Chen's [positive-rate threshold](https://arxiv.org/html/2612.43527v1#S1) instead lets the length grow at fixed alphabet.

- [Blackburn, Etzion and Ng, Example 1](https://doi.org/10.1016/j.jcta.2010.02.009) supply the three-column example at odd alphabet sizes. [Owen and Ng, Examples 1.2 and 3.1](https://ajc.maths.uq.edu.au/pdf/62/ajc_v62_p140.pdf#page=6) recall that example and extend the construction to $t+1$ columns with $q=tk+1$. Giving each extra word a new private letter in each column handles the remainder. Appending one constant column preserves every score difference. These two extensions already give the unrestricted lower bounds.
- [Chen and Chen, Theorems 1.4 and 1.5](https://www.sciencedirect.com/science/article/abs/pii/S0304397523001135) give the strength-two results. The displayed floor $\lfloor 3(q-1)/2\rfloor$ at length three covers $q\ge3$, **including even $q$**. At $q=1,2$ use the $q$ branch of Theorem 2 directly. At length four their value $3q$ for $3\mid q$ rules out extending the second formula to $t=2$. Their Example 1 gives the nine-word case. The paper here checks it in linear coordinates modulo three.

## The overlap with identifiable parents

For each descendant the identifiable parent property (IPP) requires a word common to all eligible parent sets. Every nearest word of a traceability code works. [Staddon, Stinson and Wei](https://doi.org/10.1109/18.915661) are credited with the implication and separation in [Silverberg, Staddon and Walker, Lemma 3 and Example 4](https://www.math.unl.edu/~jwalker7/papers/taipp.pdf#page=2). Their three-word example in the article shows the effect of a tie.

At the first length the gap to the earlier argument is short. Choose one equal-letter pair in each column, giving its edge that column's color. The [Ma–Xiong criterion](https://doi.org/10.1007/s12204-008-0487-8), also [Xiong, Ma and Shen, Theorem 3.1](https://doi.org/10.1007/s10623-007-9083-4) for more than $q$ words, allows at most one vertex incident to more than one color. If two rows each scored at least two on a vector of repeated letters, one could choose the pairs to witness both. Join those rows wherever they both score.

If one row has two marked positions, choose a repeated-letter vector keeping those hits. Prescribe $t$ positions including both, using other suppliers. Fill the last from the same suppliers. Each supplier had at most one hit on the original vector, hence at most two now. That is enough to contradict strict tracing. The subsequent count $t|C|\le(t+1)(q-1)$ already occurs in the [proof of Alon and Stav, Theorem 4.2](https://www.tau.ac.il/~nogaa/PDFS/asuri5.pdf#page=8). The proof in the article handles the first and second lengths together and does not require the IPP theorem.

For a concrete comparison, at $t=3$ and $q=7$ take the eight words

```text
0111  0222  1033  2044  3305  4406  5550  6660
```

They have one shared position per word. Add `0000`. The resulting code has IPP of order three. Any nonzero letter of a descendant forces its unique owner at that position. Supplying four zeros without the added word would require four parents. Yet `0111`, `1033` and `3305` supply `0001`, scoring 2, 1 and 1 against the added word's 3. This common-center pattern is related to Type V of Xiong, Ma and Shen, Theorem 4.5. No optimality for IPP is asserted.

## Limits of the comparison

The upper bound after adding a second coordinate needs a further argument. A repeated cell in each column now permits a row with two marks. The proof in the paper uses the actual supplying words to force a second row sharing both cells and then to force one of those cells on all rows. The no-constant maximum is attained by using the first-length construction at strength $t+1$.

The comparison used the publisher's displayed results for Chen and Chen and the abstract of [Chang and Hsu](https://doi.org/10.1007/s10623-025-01748-z), together with Chen's account of their Theorems 5 and 6. The latter work addresses minimum-distance conditions and bounds at strengths three and four. Full texts of these two articles were unavailable for this comparison. In particular the checked statements leave open how much of the short-length argument might already be implicit in their proofs. The [bibliography](paper/references.bib) gives editions and identifiers.
