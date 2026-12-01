# Priority review

Checked 2026-12-01 UTC. The claims are \(\chi_v^g(P(n,k))=3\) for odd \(k\ge3\) and odd \(n\ge9k\), and for \(k\in\{3,5,7\}\) at every odd \(n>2k\). In this notation the graph has \(2n\) vertices.

## Primary result and overlaps

Sundarrajan R. and Murugan V., *Ars Combinatoria* 168 (2026), 123–137, give the vertex-gap convention and the chromatic lower bound in Definition 2.1 and Lemma 2.2. Their Theorem 3.1 and Corollary 3.2 identify the value \(2\) exactly with even \(n\) and odd \(k\). The period-two columns used here are taken from that bipartite labelling. For odd orders the outer cycle alone gives the lower bound \(3\). [Publisher landing page](https://doi.org/10.61091/ars168-08) · [Version of record](https://combinatorialpress.com/article/ars/volume-168/gap-vertex-labellings-of-generalized-petersen-graphs.pdf)

Their Theorem 3.3 already covers non-bipartite parameters with \(5\mid n\) and \(5\nmid k\). This overlaps both ranges when its hypotheses hold. Their Theorem 3.8 covers \(n=3k\), \(k\ge3\), including \((n,k)=(9,3),(15,5),(21,7)\) in the fixed-step range. The other stated families in Table 1 have even \(n\) or a different \(k\) from those treated here. Conjecture 4.1 also includes the exceptional pairs \((3,1),(6,2)\), the published bipartite cases, and non-bipartite pairs outside the two ranges. [Table 1 and main results](https://combinatorialpress.com/article/ars/volume-168/gap-vertex-labellings-of-generalized-petersen-graphs.pdf#page=4)

Dehghan, Sadeghi and Ahadi introduce proper gap labellings and study their complexity. Weffort-Santos, Campos and Schouery establish structural results for cycles and several other graph families. Their Petersen graph example in Figure 1 concerns an edge gap labelling. The vertex gaps in this work depend on the labels of the three neighbouring vertices. [Dehghan–Sadeghi–Ahadi](https://doi.org/10.1016/j.tcs.2013.05.027) · [Weffort-Santos–Campos–Schouery](https://doi.org/10.1016/j.dam.2023.07.020)

## Scope of the construction

The nine-row construction compresses each relevant local profile to a finite check at \(k=7\). Within the alternating prefix, insertion of two columns preserves the edge constraints at fixed \(k\). For \(k=3,5,7\) the search produced \(39\) finite words, including the prefix-compatible bases at \(n=23,35,47\). The finite words are recorded in Lean. The two ranges include prior cases as listed above. Exact-title, DOI, parameter-range, and indexed Lean and AI searches did not identify a prior proof covering either whole range. Historical priority remains undetermined.

## AI and formal catalogue searches

The 2026-12-01 Left to Solve search for “gap-vertex generalized Petersen graphs” returned one entry, arXiv:2607.19412, on the zero-forcing number of \(P(n,3)\). Its statement concerns zero forcing. The GitHub search for open pull requests targeting main with ars168-08 in the title returned no hits in the associated public agent repository. These checks have bounded coverage. [Left to Solve](https://lefttosolve.com/) · [Zero-forcing paper](https://arxiv.org/abs/2607.19412) · [GitHub search target](https://github.com/lefttosolve2/open-math-agents)
