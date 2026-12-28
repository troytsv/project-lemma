# The integer question for sixteen blocks

W. H. Mills (1979) asked how large the ratio $v/k$ can be when the number of blocks is fixed. Here the capacity $k$ is also prescribed. Attaining the best ratio at one capacity can leave the answer at a neighboring capacity uncertain.

## The fractional optimum

Replace each point by the set of block labels containing it. These sets intersect in pairs. Giving each set its multiplicity divided by $k$ puts total weight at most one on each label. [Hall, Horsley and Stinson, Lemmas 3.1 and 3.4](https://arxiv.org/pdf/2309.00213v1#page=4), relate the fractional matching problem, the data limit and the ratio in Mills's problem. They attribute the sparse support observation in Lemma 3.2 to Füredi.

[Jack Koch, Part I, Theorem and Classification](https://hexagonmath.org/pdf/2612.08755v1#page=3), proves that the greatest mass on sixteen labels is $31/9$. He also decides when the ratio is attained. For $d\ge1$, the covering number at $(v,k)=(31d,9d)$ is sixteen if $3$ divides $d$, and seventeen otherwise. In particular, the upper bound already drops by one from $\lfloor31k/9\rfloor$ for remainders 9 and 18 modulo 27.

The nineteen types in the repeatable construction come from Koch's classification. Setting all four parameters $z_i$ equal to one and scaling by 27 gives multiplicities 5, 6 and 3 on nine, six and four types respectively. This supplies $9\cdot5+6\cdot6+4\cdot3=93$ points. The upper proof also uses small intersecting families, extensions and prices as in Koch's argument. Its [finite checks](formal/README.md) keep track of the original sets even when their new weights are zero.

## What the integer bound adds

Below that ceiling, there is a further loss of one point at capacities congruent to $3,7,8,12,13,14,19,23,24,25$ modulo 27, with $13$ itself excepted. The formula and constructions apply from $k=3$.

* [Gordon, Kuperberg and Patashnik, Table 2 and its key](https://arxiv.org/pdf/math/9502238v1#page=5), already record $C(10,3,2)=C(24,7,2)=17$. The entry at $(24,7)$ credits a construction of Todorov. At $(27,8)$, the entry 17 gives an upper bound. See also [Gordon and Stinson, Table 1.33](https://dmgordon.org/papers/hcd.pdf#page=4). The [capacity-eight exclusion](formal/EightNo.lean) rules out sixteen blocks at $(27,8)$.
* Jan de Heer and Steve Muir's 2010 design for $(44,13)$ and Koch's ceiling already give the maximum 44 at 13. The [incidence lists](formal/C16Data.lean) transpose the design in [Daniel Gordon's La Jolla Coverings Repository, version 1.2.1](https://doi.org/10.5281/zenodo.24119701), under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). The exceptional point at 13 disappears at 40. The upper bound there rules out 137 even though $137/40<31/9$.
* At capacity 24 the maximum is 78 with [fourteen blocks](https://github.com/troytsv/project-lemma/releases/tag/fourteen-block-deficits-v5.0.5) and 81 with [fifteen](https://github.com/troytsv/project-lemma/releases/tag/fifteen-block-maxima-v1.0.1). De Heer and Muir's 2011 design attains 81 with fifteen blocks. Here the key exclusion is $82$ with **sixteen** blocks, right at the ratio $41/12$ used in the proof. The archived seventeen-block covering of 84, obtained by quadrupling the $(21,6)$ design, covers 82 and 83 by restricting to those points and filling any spare places. [Koch, Part II, Theorem 1](https://hexagonmath.org/pdf/2612.08755v1#page=8), gives the matching ceiling $\lfloor 46\cdot24/13\rfloor=84$ for seventeen blocks.

More generally, for $v\ge k\ge3$, compare the two successive maxima. Precisely the orders $V_{15}(k)<v\le M(k)$ require sixteen blocks. [Paper 022](https://github.com/troytsv/project-lemma/releases/tag/fifteen-block-coverings-v1.0.4) gives an earlier interval and [Paper 031](https://github.com/troytsv/project-lemma/releases/tag/fifteen-block-maxima-v1.0.1) supplies $V_{15}$ for every such capacity. The [formal statements here](Statement.lean) concern the sixteen-block threshold. These comparisons use the cited results and archived constructions as well.
