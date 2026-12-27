# Imbalance of Latin Rectangles at Fixed and Growing Height

**036 · [Read the article](paper/paper.pdf) · [Statements in Lean](Statement.lean)**

How evenly can a seating plan space every pair of people over several rounds? Each row below is one round. Everyone takes a different seat from round to round. This is the column condition of a Latin rectangle.

```text
0 1 2 3
3 0 1 2
2 3 0 1
```

The seats are in a line. Count the distance between neighbors as one. People 0 and 1 sit next to each other in all three rounds, so their distances total 3. For 0 and 2 the total is 6. Summing over rounds gives the following six totals.

| Pair | 01 | 02 | 03 | 12 | 13 | 23 |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| Total distance | 3 | 6 | 5 | 5 | 6 | 5 |
| Distance from the mean of 5 | 2 | 1 | 0 | 0 | 1 | 0 |

The **imbalance** is the sum of the last row, here 4. This is the minimum. Allow repeated seats across rounds and the minimum drops to 2. The [example checker](verification/examples.py) covers all $24^3$ lists of three permutations by relabeling the first row. Of these lists, 576 satisfy the column condition.

## When the number of rounds grows

For $k$ rounds and $n$ people, the mean total distance is $k(n+1)/3$. It depends only on the dimensions. Write $A(k,n)$ for the smallest imbalance of a Latin rectangle.

Suppose first that there are three rounds for every five people, so $n=5t$ and $k=3t$. At these heights the lower estimate from [010](https://troytsv.github.io/project-lemma/papers/010/) is negative. Theorem 1 puts $A(3t,5t)$ between two positive constant multiples of $n^3$ for every $t\ge2$.

The same order holds simultaneously for every height $2\le k\le\alpha n$ once $n$ is large enough, for any fixed $0<\alpha<6/\pi^2$. The lower bound uses cosine weights on the first row. The upper construction uses two cyclic grids to spread out the symbols, sorts each row, then repairs repeated seats within short intervals of columns. A repair can either increase or decrease the total distance for a pair. Keeping those signs through the calculation keeps the estimate uniform. The upper bound works for every fixed proportion below one. At $k=\lfloor6n/\pi^2\rfloor$ the two bounds here have different orders.

## When the number of rounds stays fixed

For each $k\ge2$, the ratio $A(k,n)/n^3$ tends to a number $L_k$ between $1/12$ and $38$. To bound it from above, take *any* $k$ permutation rows of width $N\ge1$, even with repeated seats. Divide their imbalance by $N^3$ and add $k/N$. The infimum of these bounds is exactly $L_k$. At width four, the less restricted score 2 above gives $L_3\le2/64+3/4=25/32$. The correction is essential. The two rows `01` and `10` already have score zero, although $L_2$ is positive.

Theorem 2 gives explicit errors for finite widths. In particular $A(k,n)/n^3$ tracks $L_k$ even for $k=o(\sqrt n)$. This comparison does not determine whether $L_k$ itself converges as $k$ grows. For sharper numerical bounds on two rows see [011](https://troytsv.github.io/project-lemma/papers/011/).

[Relation to prior work](PRIORITY.md) · [Proof and checks](PUBLICATION.md) · [Rebuild the proof](formal/README.md)
