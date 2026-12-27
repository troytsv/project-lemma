# Four prescribed translates of a progression-free set

**038 · [Read the article](paper/paper.pdf) · [Statements in Lean](Statement.lean)**

Translate a finite set $S$ by each of four given shifts $t \in T$. When can the union of the four translates have only twice as many elements as $S$?

Assume that in each of $S$ and $T$ the equation $x+z=2y$ forces $x=y=z$, even when $x=z$. The ambient abelian group may be infinite. For nonempty $S$, equality forces a square of shifts and a cross of rows in each occupied coset of a subgroup isomorphic to $\mathbb F_3^2$. The occupied cosets must themselves satisfy the same progression condition in the quotient. Conversely one may choose the centre of each cross independently.

## Why the directions matter

In $\mathbb F_3^2$ take the four shifts $Q=\{(0,0),(1,0),(0,1),(1,1)\}$. Start with the cross $C=\{(1,0),(2,0),(0,1),(0,2)\}$. With coordinates reduced modulo three, the table counts ordered representations of a sum. The first coordinate runs across the columns.

| Second coordinate | 0 | 1 | 2 |
| ---: | ---: | ---: | ---: |
| 2 | 2 | 2 | 0 |
| 1 | 2 | 2 | 2 |
| 0 | 2 | 2 | 2 |

All eight sums in $C+Q$ occur twice. Changing the rows to $Q$ gives all nine sums in $Q+Q$, four of them just once.

## Recovering equality

For at least four shifts there is a greatest subset $R\subseteq S$ with $|R+T|=2|R|$. Test the shifts first. Unless they form a square with independent order-three directions, $R$ is empty. For a square, delete every row $x$ whose translate $x+T$ contains a sum represented only once. One simultaneous deletion recovers $R$.

For example, if 24 rows give 49 sums, the shifts must form a square and at least 20 rows survive. Table 3 attains 20. With 21 rows and 44 sums, the size estimate alone does not force a square. Four unique sums suffice to force one when there are four shifts.

From this directory, use Python 3.9 or later to try the [examples](checks/README.md).

```sh
python3 checks/four.py --case 24
python3 checks/four.py --case 21
python3 checks/four.py --case integer
```

The last example shows why counting unique sums without testing the shifts can leave a spurious row. The paper also gives a bound for any three prescribed shifts and a stronger bound for five or more. The optimal growth factor for four shifts in the integers remains open here.

[Verification record](PUBLICATION.md) · [Formal proof guide](formal/README.md) · [Earlier work](PRIORITY.md)
