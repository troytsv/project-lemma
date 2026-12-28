# Why can’t exactly ten four-element patterns survive?

[Problem 018, version 5.0.5, pp. 4–5](https://github.com/troytsv/project-lemma/releases/download/fourteen-block-deficits-v5.0.5/fourteen-block-deficits-v5.0.5.pdf#page=5) uses fourteen labels, one per block. A pattern lists the blocks containing a point. Every two patterns intersect. We use the positive weights after the reduction on page 4. Their sum is at least 1320, and the load at each label (the weight of patterns containing it) is at most 405.

Every pattern has at least four labels, since its loads together count all the weight and $3\cdot405<1320$. Suppose exactly ten patterns have size four. Call these ten **rows**.

## How many pairs of rows can meet twice?

For a row of weight $w$, its four loads count every pattern once and the row itself three more times. Thus $1320+3w\le1620$, so its deficit $d=100-w$ is nonnegative. Extra meetings with other patterns cost at most $3d$ in total weight.

If the ten rows weigh $F$ altogether, total load is at least $5\cdot1320-F$ and at most $14\cdot405$. Hence $F\ge930$. The ten deficits sum to at most **70**.

Two rows sharing two labels satisfy $3d\ge100-d'$ and the reverse inequality. Adding gives $d+d'\ge50$. Three shared labels would double the right sides, forcing $d+d'\ge80$. Two disjoint pairs of rows meeting twice would cost at least 100. If two such pairs share a row of deficit $d$, the other two deficits are each at least $(100-d)/3$. Then $d+2(100-d)/3\le70$ gives $d\le10$. Yet even one such pair requires $3d\ge100-(70-d)$, so $d\ge15$.

Thus at most one pair meets twice. Every other pair meets once.

## Count the labels of degree four

Let $f$ count the rows containing a label. Five rows there would weigh at least $500-70>405$. If $f=0$, every pattern would still have at least four labels among the other thirteen. Those loads would sum to at least $4\cdot1320>13\cdot405$.

Each row has degree sum at least $4+9=13$, counting itself four times and every other row at least once. Hence $\sum f^2\ge130$ and $\sum f=40$. If $a,h$ count labels of degree one and four, respectively, then

$$
2(a+h)=\sum(f-2)(f-3)\ge130-5\cdot40+6\cdot14=14.
$$

In a row let $q,l$ count its degree-four and degree-one labels. Its degree sum is at most $12+q-2l$, so $q\ge1+2l$. Since $q+l\le4$ as well, the upper bounds on $l$ for $q=1,2,3,4$ are respectively $0,0,1,0$. Thus $q+l\le\binom q2+1$ and $2q\le\binom q2+3$.

Across the rows, $\sum q=4h$ and $\sum l=a$. Only the one possible double meeting can repeat a pair of labels. Hence $\sum\binom q2\le\binom h2+1$, giving

$$
4h+a\le\binom h2+11,\qquad 8h\le\binom h2+31.
$$

Since $10\le4h\le40$, only $3\le h\le10$ is possible. For $h=3,4,5$, using $a\ge7-h$ makes the first left side exceed its bound by at least $2,2,1$. For $h=6,\ldots,10$ the second exceeds its bound by $2,4,5,5,4$. No value survives.

This excludes exactly ten rows. The reduction to small support and the other row counts are separate steps in the paper.

*Prepared by OpenAI Codex. No human review of this note.*

Earlier editions · [Problem 018, version 5.0.4, pp. 4–5](https://github.com/troytsv/project-lemma/releases/download/fourteen-block-deficits-v5.0.4/fourteen-block-deficits-v5.0.4.pdf#page=5) · [Problem 018, version 5.0.3, pp. 4–5](https://github.com/troytsv/project-lemma/releases/download/fourteen-block-deficits-v5.0.3/fourteen-block-deficits-v5.0.3.pdf#page=5) · [Problem 018, version 5.0.2, pp. 4–5](https://github.com/troytsv/project-lemma/releases/download/fourteen-block-deficits-v5.0.2/fourteen-block-deficits-v5.0.2.pdf#page=5) · [Problem 018, version 5.0.1, pp. 4–5](https://github.com/troytsv/project-lemma/releases/download/fourteen-block-deficits-v5.0.1/fourteen-block-deficits-v5.0.1.pdf#page=5) · [Problem 018, version 5.0.0, pp. 4–5](https://github.com/troytsv/project-lemma/releases/download/fourteen-block-deficits-v5.0.0/fourteen-block-deficits-v5.0.0.pdf#page=5)
