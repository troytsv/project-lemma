# Earlier results on half-size coverings

## The additive question

Let $g\ge3$ be fixed, $Q=2^m$ and $t=m+g-1$. In [§10, Question 1](https://hexagonmath.org/pdf/2612.09545v1#page=10), Adam Morello asks how small the excess $C(gQ,gQ/2,t)-2^g Q$ can be. [Theorem 1 of that paper](https://hexagonmath.org/pdf/2612.09545v1#page=2) proves that the excess is nonnegative and gives an upper bound of order $Q^{1-1/(g-1)}$.

A closer comparison uses his Theorem 5. Write $\alpha=\log_2(2-2/g)$. Morello's starting family $D$ has $2^g(Q-1)$ blocks. If those blocks are retained, the number of further blocks needed satisfies

$$
Q^\alpha/4\le A_{\rm any}=O_g(m\log(m+1)Q^\alpha).
$$

Even arbitrary new blocks are allowed here. Subtract $2^g$ to obtain the excess. This gives a stronger unrestricted upper bound than the one just quoted. The lower bound on additions requires $D$.

[Paper 054, Theorem 1](paper/paper.pdf#page=1) changes the initial family. For every integer $m\ge g+3$, the excess is less than $4(2^{g-1}-2^a)t^3/g-2$ whenever $a\ge0$ is an integer with $2^a\mid g$. For $g=4$, $m=10$, a more economical [local construction](GUIDE.md) gives 18,174 blocks. At these parameters Morello's Theorem 12, using the three codimensions $3+3+3=m-1$ when one group is empty, gives $16(1024-1)+16\cdot3\cdot127+6=22470$. These are upper bounds. The exact value is unresolved here.

[Theorem 2](paper/paper.pdf#page=1) gives a matching cubic order for the minimum excess when at most $2^{\lfloor t/64\rfloor}$ blocks fall outside the affine hyperplane traces for a single labelling in $t$ binary coordinates. Any traces may be omitted. An exceptional block can serve several traces. For $r=\lfloor t/64\rfloor\ge1$ the lower bound above $2^{m+g}$ is $324(2^{g-1}/g-1)r^3-2$. Once $r\ge\max(2g,g+40)$ we have a matching order $(2^{g-1}/g)t^3$ with absolute constants even for varying $g$. The [separate repair calculation](paper/paper.pdf#page=4) on its own would be insufficient, as the six-point example shows.

## Nearby results and ingredients

* [Morello's binary coset construction](https://hexagonmath.org/pdf/2612.08981v1) treats three groups. [Adrián Castro Puertas, Theorem 1](https://hexagonmath.org/pdf/2612.11334v1#page=2) proves optimality in the shared-label model specified there for $m\ge5$. A triple word gives all eight choices of halves whose normals have equal projections onto the first $m-1$ coordinates after fixed changes of basis. A half word gives two blocks. Both take a full group and omit another, and they take opposite halves of the remaining group. Our condition concerns the number of arbitrary blocks relative to one labelling, with no word restriction on those blocks.
* [Gordon, Kuperberg and Patashnik, §4](https://arxiv.org/pdf/math/9502238) already restrict geometric coverings and replace oversized blocks. [Gordon, Kuperberg, Patashnik and Spencer, Theorem 4](https://arxiv.org/pdf/math/9511224#page=4) prove an asymptotic density estimate for fixed block size and strength. Here both grow, and even a relative error tending to zero can be much larger than the excess in Question 1.
* [Horsley and Singh, Lemma 8](https://arxiv.org/pdf/1706.06825#page=8) replicate a geometry. In the binary case this gives half-size blocks of size a multiple of $2^{t-1}$. [Eric Dwares, Theorem 1](https://hexagonmath.org/pdf/2612.07279v1) proves rigidity up to one extra block on $2^t$ points at strength $t\ge4$. Here $gQ<2^t$.
* The distinct slopes use the field construction of a partial spread in [Honold, Kiermaier and Kurz, Lemma 3](https://arxiv.org/pdf/1611.06328#page=5). For the averaging over field elements compare [Alon, Goldreich, Håstad and Peralta, Construction 3](https://johanhastad.se/almostindep.pdf#page=10).
* [Schönheim's recursion](https://msp.org/pjm/1964/14-4/pjm-v14-n4-p29-s.pdf) gives the half-size lower bounds. The six-cell and seven-cell components of the example come from the transversal constructions of [Thomassé and Yeo, §4](https://perso.ens-lyon.fr/stephan.thomasse/liste/strondom.pdf).

## Scope of the comparison

The 2 January 2027 search included the original questions, related papers and indexed preprints on Hexagon and arXiv, and the Left to Solve catalogue. Search terms included binary affine coverings, half-size blocks, partial spreads and induced covering designs. We found no earlier cubic upper bound at these parameters or matching order with the stated allowance for shared blocks. This comparison cannot establish historical priority. The unrestricted order of the excess and the optimal completion of a prescribed family are separate questions.
