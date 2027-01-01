# 049 · Can we keep all eleven blocks?

[Completing Steiner packings one link at a time](README.md) · 1 January 2027 · v1.0.0

[Build the two packings from page 2](#two-lists-on-64-points) · [Two steps on eleven labels](#two-steps-on-eleven-labels) · [Run the checks](verification/README.md)

On the labels 0 through 7, each block of four covers four triples. For example, `0246` covers `024 026 046 246`. We want every triple covered exactly once, and we may **only add blocks**. There are 56 triples, so a full list has 14 blocks.

Start with these ten blocks.

~~~text
0167 0257 0347 0356 1256 1346 1357 2345 2367 4567
~~~

One list takes `0246` as its eleventh block. The other takes `0124`. Both lists obey the rule against repeating triples. Both need three more blocks. Can we finish either list?

## Graph 0

Keep just the missing triples containing 0. Draw an edge between $a$ and $b$ when $\{0,a,b\}$ is missing. For example, `1346` already contains the pair `13`, but the triple `013` is missing in both lists. Both graphs have edge `13`.

**Why choose 0?** Four of the ten common blocks contain 0, and either choice of eleventh block makes five. There are $\binom{7}{2}=21$ triples through 0. Each old block through 0 accounts for three, leaving $21-5\cdot3=6$. Exactly **two** of the three new blocks must contain 0. Each of those two blocks must supply a triangle in Graph 0.

The fifth block through 0 decides which edges disappear. Both choices cover `024`. Block `0246` also covers `026` and `046`, while `0124` covers `012` and `014`.

| Eleventh block | Edges left in Graph 0 | Shape |
| --- | --- | --- |
| `0246` | `12 13 23` and `14 15 45` | Two triangles meeting at 1 |
| `0124` | `13 23 26 46 45 15` | The cycle $1,3,2,6,4,5,1$ |

**With `0246`**, vertex 2 has just two neighbors, 1 and 3. Its triangle forces `0123`. Vertex 4 similarly forces `0145`. These blocks also cover `123` and `145` away from 0. The remaining triples `124 127 147 247` give `1247`. All eleven old blocks survive.

**With `0124`**, vertex 1 has just two neighbors, 3 and 5. Its triangle would require edge `35`. The proposed block `0135` would reuse `035`, already in `0356`. No completion keeps this list.

Why insist on degree two? Vertex 7 is isolated in the cycle example. The set consisting of 7 and its neighbors contains no pair, so every pair in it passes the edge test. Putting 0 back gives only `07`, too small for a block.

## When one link decides

For $2\le t<k$, a packing $P$ on $v$ labels consists of $k$-sets called blocks, with each $t$-set covered at most once. The uncovered $t$-sets, or rows, form its **leave**. Suppose the number of missing blocks is an integer $0\le m\le t$ satisfying

$$
(|P|+m)\binom{k}{t}=\binom{v}{t}.
$$

For each $i$ from 1 through $\min(m,t-1)$ require $\binom{k-i}{t-i}$ to divide $\binom{v-i}{t-i}$. A new block through a set $I$ of $i$ labels supplies $\binom{k-i}{t-i}$ rows through it. Divide the number of uncovered rows through $I$ by that quantity to get $d(I)$, the number of new blocks needed there.

**Fewer than $t$ blocks missing.** There is exactly one completion. To see why the checks stop at rank $m$, consider a label needing $d<m$ blocks. Its **link** consists of the uncovered rows through it, with that label set aside. Checking up to $d$ other labels there uses at most $d+1$ labels here. The proof shows how to fit these smaller solutions together.

**Exactly $t$ blocks missing.** Start with $I$ empty. Every permitted chain gives the same answer. An accepted packing still has a unique completion.

1. While $|I|<t-2$, take any label $x$ outside $I$ with $d(I\cup\{x\})=t-|I|-1$. If none exists, accept. Otherwise add $x$ to $I$.
2. At $|I|=t-2$, draw an edge for each pair that gives an uncovered row when attached to $I$. Put $q=k-t+2$. Choose any vertex of degree $q-1$. Such a vertex exists. Accept exactly when all its neighbors are adjacent to one another.

The key is the way back up. At each link, all but one of the required blocks use the chosen label. Put it back into the blocks filling that link. Their rows **away** from the label must also fit, just as `123` and `145` had to be free in the first list. The proof compares counts on sets one label smaller than a row, then on individual labels. The labels where the required count exceeds the proposed count give the last block at this step.

## Two lists on 64 points

Here $t=2$ and $k=4$, so we start at the graph. Each block covers six pairs. The [paper, page 2](paper/paper.pdf#page=2) compares two packings of 334 blocks. A full list has $2016/6=336$ blocks, with $63/3=21$ through each point.

**Build the full list.** Use four groups called slots $h,0,1,\omega$, with starting labels $0,16,32,48$. Each slot holds the 16 vectors $(u,v)$ over the field of four elements. Encode $0,1,\omega,1+\omega$ by $0,1,2,3$. Field addition is bitwise xor and $\omega^2=1+\omega$. To label a vector, add $4u+v$ to the slot's starting label using ordinary integers. Thus $(0,0)$ in slot 0 has label 16.

Within each slot take its four vertical lines and the sixteen lines $v=su+b$ as blocks. Across slots take one block for each pair of vectors $x,y$, in slot order

$$
(x,\ y,\ y+x,\ y+\omega x).
$$

Any two entries determine $x,y$. For instance, subtracting $y+x$ from $y+\omega x$ gives $(\omega-1)x$. Thus each pair across slots occurs once. We have covered $4\cdot120$ pairs within slots and $6\cdot256$ across them.

Now make a **twist**. On the sixteen indices where $x,y$ both have first coordinate zero, swap labels 16 and 17 in slot 0 only. Within these indices, each pair of vectors with first coordinate zero in any two slots occurs once. Permuting the slot 0 values preserves those counts.

**First list.** Delete the blocks indexed by $x=(0,0)$ or $(1,0)$ with $y=(0,0)$. They are $\{0,17,32,48\}$ and $\{4,16,36,56\}$. Their twelve pairs are now free. Putting the two blocks back completes this list.

**Second list.** Starting from the first, take the same two choices of $x$ and all four $y$ with second coordinate 1. Use the original $y$ to select these eight blocks. Swap labels 0 and 4 in slot $h$ in those blocks only. This creates a different input. No block may change during completion.

In slots $1,\omega$ the swap just permutes partners because adding $(1,0)$ or $(\omega,0)$ preserves the second coordinate of $y$. In slot 0 the partners of label 0 in these blocks change from $16,21,25,29$ to $17,21,25,29$, with the opposite change at 4. The neighbors of 0 are now **16, 32, 48**. They fail the triangle test because the block indexed by $x=y=(0,1)$ is $\{1,16,32,51\}$ and already covers $\{16,32\}$.

The [Python check of all 2,016 pairs](verification/README.md#check-all-2016-pairs) counts each pair in the actual lists and compares the uncovered pairs with these predictions. Omit the twist and the same three neighbors form a triangle.

## Two steps on eleven labels

Section 6 asks which **abstract families of four-sets** on `123456abcde` can be supplied exactly by six-point blocks. Neither family can be the leave of a packing on these eleven labels. Each triple lies in eight possible rows, but both the prescribed count and every old block's contribution would be multiples of three.

For the first family take the ten four-sets of `123456` containing 6. Match $a,b,c,d,e$ with $1,2,3,4,5$ respectively. Add each letter to every triple from `123456` avoiding its matched digit. This gives $10+5\cdot10=60$ rows. The second family consists of all four-sets in `12456c 1236de 1346ab 256abd`.

In both families choose 1 and then 2. The counts are $d(1)=30/10=3$ and $d(12)=12/6=2$. In both graphs `a` and `b` are isolated and `c` has neighbors `456`. The first graph fails because `1245` lacks 6, so `45` is absent. In the second graph `45` and `de` replace `5d` and `4e`. The two cliques on `456c` and `36de` now partition the edges.

To follow the hand calculation backwards, restore 2 to obtain `2456c` and `236de`. The block that avoids 2 at that step is `346ab`. Restore 1 to all three, then add `256abd`.

## Beyond consecutive sizes

For a smaller example with $k=4$, $t=2$ and just one block missing, [try the thirteen-label calculation](verification/README.md#check-the-exact-count).

We reuse the eight-label exchange from [Project Lemma 047](https://github.com/troytsv/project-lemma/blob/small-leaves-v1.0.0/problems/047-small-leaves/GUIDE.md). Its decomposition theorem allows repeated rows for $k=t+1$. Here the rows are distinct, $k$ can be any size above $t$, and a single chain decides the case $m=t$. For fixed $t,k$, which orders admit a failure at that deficit? The 64-point example settles one instance.

[Paper](paper/paper.pdf) · [Earlier work](PRIORITY.md) · [Check the examples](verification/README.md) · [Proof map](PUBLICATION.md)
