# Completion with all old blocks retained

## Which part of the question changes?

Andrew Nagarajah’s [CMS Winter Meeting abstract](https://www2.cms.math.ca/Reunions/hiver26/abs/cdt) announces a sharp answer for large packings with block size $t+1$ by studying the uncovered sets. The abstract gives no numerical threshold. [Project Lemma 047](https://github.com/troytsv/project-lemma/releases/tag/small-leaves-v1.0.0) treats this block size, allows repeated uncovered sets in its decomposition theorem and gives a sharp gap for maximal packings at every nontrivial order admitting a Steiner system.

[This paper](paper/paper.pdf#page=1) takes **distinct** uncovered sets. The block size can be any $k>t$. Below a deficit of $t$ blocks, divisibility through rank $m$ suffices. At a deficit of exactly $t$ blocks with full divisibility, completion is equivalent to a graph test at the end of any permitted chain, unless the chain accepts earlier. The extension step preserves a given solution of the smaller problem. We leave open which orders admit failures for general $t,k$.

## Why a positive split matters

* **Uniqueness.** [Frankl and Pach, Corollary 1](https://www.renyi.hu/~pfrankl/1983-4.pdf#page=1) already imply uniqueness whenever $m<2^t$. Two different splits would give a nonzero null design supported on at most $2m$ blocks. This comparison concerns solutions when they exist.
* **Signed solutions.** For $v\ge k+t$, [Wilson, Theorem 3](https://doi.org/10.1016/S0195-6698(13)80046-7) permits coefficients of either sign under full divisibility. [Cui et al., Lemma 4.2 and Section 8.1](https://arxiv.org/abs/2612.48332v1) use removals in the consecutive-size case. In [Figure 1(b)](paper/paper.pdf#page=2), removing one block would undo the obstruction. Keeping it prevents completion.
* **Other decompositions.** The six-cycle in that example is also the graph $L(3,1)$ in [Kurz, Theorem 2.3(2)](https://hexagonmath.org/pdf/2612.08273v3#page=5), after dropping the isolate. In [Kurz, Theorem 1](https://hexagonmath.org/pdf/2612.11584v1#page=3), the object decomposed in the dense case is $G-T$ for a suitable choice of reserve and any subset $T$ of that reserve leaving $G-T$ divisible. Here the object to be decomposed is the prescribed leave itself.

These comparisons delimit the result. We make no claim of historical priority.
