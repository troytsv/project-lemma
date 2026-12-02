# Five-point reflection growth and a uniform prime cutoff for critical restricted sumsets

For a set $B$ in the field of residues modulo a prime $p$, let $R(B)$ consist of the values $2b-c$ with $b,c\in B$. If $B$ has five points and contains no nonconstant three-term arithmetic progression, then **$|R(B)|\ge16$ at every prime and $|R(B)|\ge17$ for $p\ge19$**. Both constants are sharp.

| Prime | Five-point set attaining the bound | Number of reflections |
| --- | --- | --- |
| 17 | $\{0,1,3,7,8\}$ | 16 |
| 19 | $\{0,1,3,4,9\}$ | 17 |
| 23 | $\{0,1,3,4,11\}$ | 17 |

For a second set $A$, write $A\oplus B=\{a+b:a\in A,\ b\in B,\ a\ne b\}$. If $|A|+2|B|\le p+1$ and $|A\oplus B|=|A|+|B|-2$, the ordinary sumset $A+B$ cannot have size $p-1$ when $|B|=5$. This holds for every prime and requires no assumption of progression-freeness on the input sets. A hypothetical endpoint would force $B$ to be progression-free with at most 14 reflections.

For sets of arbitrary size $n\ge5$, one absolute cutoff $P$ suffices for every prime $p>P$. Above this cutoff, every progression-free $B$ has at least $3n$ reflections, and the same critical endpoint is excluded. Henriot’s small-doubling theorem already gives the qualitative growth needed for this implication. The paper gives a direct triangle-removal proof in Lean. Zhang and Li’s earlier classification excludes the endpoint for distinct sets under the stated size restriction, including the small size gaps. The equal-set case requires a separate argument and the paper gives such arguments under the stated cutoffs and model hypothesis. [Zhang–Li, Theorem 1.1 and Table 1](https://arxiv.org/pdf/2609.23343v1#page=4) · [Priority and sources](solution/PRIORITY.md)

**Research preprint, version 2.0.1.** The proof and its precise hypotheses are checked in Lean. Independent human peer review is pending. [Paper](paper/paper.pdf) · [Formal verification](formal/VERIFICATION.md) · [Theorem contracts](formal/theorem-contracts.json) · [Release](https://github.com/troytsv/project-lemma/releases/tag/sparse-critical-sumsets-v2.0.1) · [Version history](PUBLICATION.md)
