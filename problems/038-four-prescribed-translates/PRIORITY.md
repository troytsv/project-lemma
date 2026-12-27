# Earlier work on prescribed translates

For finite sets $S,T$ in an abelian group, the [paper](paper/paper.pdf) asks when four shifts give $|S+T|=2|S|$. In each set $x+z=2y$ must force $x=y=z$, even when $x=z$. Forbidding only progressions with three distinct terms would spoil even the three-shift bound. Any three points of $\mathbb F_2^2$ added to themselves give four sums.

## The known example of order nine

In $H=\mathbb F_3^2$ take the square $Q=\{0,1\}^2$ and the cross $C$ of four nonzero points on the coordinate axes. Every point except $y=(2,2)$ occurs twice in $C+Q$. The blocks $C$ and $y-Q$ are exactly the strong external difference family in [Huczynska and Paterson, Example 3.3](https://arxiv.org/pdf/1611.05652v1#page=5). For these parameters [Huczynska, Jefferson and Nepšinská, Table 2](https://research-repository.st-andrews.ac.uk/bitstream/handle/10023/21447/Huczynska_2021_CC_Strongexternal_CC.pdf?sequence=1#page=10) list one equivalence class in $H$ and none in the cyclic group of order nine. In the terminology of [Kreher, Li and Stinson](https://arxiv.org/pdf/2503.09325v2#page=2), $(C,Q-y)$ is a two-fold near-factorization.

[Theorem 2](paper/paper.pdf#page=2) starts with no prescribed subgroup or missing sums. For nonempty $S$, equality forces a copy of $H$, a translate of $Q$ for the shifts and one cross in the same directions in each occupied coset. The occupied cosets must be progression-free in the quotient. Conversely, subject to that condition, the centres can be chosen independently.

## Choosing shifts

[Bollobás, Leader and Tiba, Theorem 1](https://arxiv.org/pdf/2204.07559v2#page=2) choose three shifts from an integer set $D$ with $3\le|D|\le n=|S|$ to get at least $n+|D|-1$ sums. [Paper 004, §3](https://github.com/troytsv/project-lemma/blob/sparse-critical-sumsets-v2.0.6/problems/004-sparse-critical-sumsets/paper/paper.tex#L259-L270) gives $|S+D|\ge n+|D|+1$ over the integers for progression-free $S$, $n\ge5$ and any finite $D$ with $|D|\ge2$.

Here every prescribed progression-free triple gives at least $2n$ sums. Work in preparation on integer reflections shares this [three-shift argument](paper/paper.pdf#page=3). In the terminology of [Loh and Pagh, Definition 2.1](https://arxiv.org/pdf/1202.1111v3#page=4), every subfamily of rows $x+T$ has nonpositive excess. [Hall’s theorem](https://londmathsoc.onlinelibrary.wiley.com/doi/10.1112/jlms/s1-10.37.26) then gives two sums per row, all distinct.

[Sanders, Theorem 1.4](https://arxiv.org/pdf/math/0611304v2#page=2) studies $S+S$. [Elsholtz, Ruzsa and Wurzinger](https://www.impan.pl/en/publishing-house/journals-and-series/acta-arithmetica/all/220/3/116127/sumset-growth-in-progression-free-sets) restrict progressions in the sumset. Here $C+Q$ contains a whole line.

## Unique sums and recovery

For four shifts equality is equivalent to having no uniquely represented sum. Every sum present then occurs exactly twice.

* [Leung and Schmidt, Theorem 7](https://www3.ntu.edu.sg/home/Bernhard/Publications/pub/UniqueSums1.pdf#page=14) give a coset decomposition when two sets containing zero generate a sufficiently large finite abelian group and have no unique sum. For two four-point sets they require group order greater than $12^{3/2}$.
* [Grynkiewicz, Theorem 4.1](https://arxiv.org/pdf/0710.1041#page=12) treats $|S+T|=n+|T|$. Two crosses at distinct integer heights in $H\times\mathbb Z$ with shifts $Q$ at height zero give 16 sums, while $n+|T|=12$.
* [Grynkiewicz and Wang, Theorem 1.8](https://arxiv.org/pdf/2601.17922v1#page=4) require a strict upper bound on the sum of multiplicities truncated at $t$. At equality with $S$ nonempty, $n\ge4$. For $t=2,3,4$ the sum is $4n$, above the respective thresholds $2n+4,3n+2,4n-2$.

[Di, Proietti, Telatar, Richardson and Urbanke, Definition 1.1 and Lemma 1.1](https://doi.org/10.1109/TIT.2002.1003839) give the stopping-set interpretation of iterative deletion. For four shifts the stopping sets are precisely the subsets $U\subseteq S$ with $|U+T|=2|U|$.

[Section 6.1](paper/paper.pdf#page=14) tests the shifts first. Outside the square, $20|S+T|\ge41n$, at least $n/5$ sums are unique and only the empty subset qualifies. On the square, delete all rows containing a unique sum simultaneously. This single round leaves the greatest equality subset and costs at most $4(|S+T|-2n)$ rows. Table 3 gives 24 rows and 49 sums requiring all four deletions.

The [formal statements](Statement.lean) cover arbitrary abelian groups. Over the integers the square cannot occur. The stronger integer bound $4|S+T|\ge9n$ for four shifts remains undecided here. The [contribution statement](paper/paper.pdf#page=16) records the roles of Troy Valiyaparampil, OpenAI Codex and Gemini Neon. This comparison makes no claim of historical priority.
