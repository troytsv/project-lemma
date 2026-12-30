# Zero sums modulo a prime power that survive modulo its square

**043 · [Paper](paper/paper.pdf) · [Theorem statements](Statement.lean) · [Earlier work](PRIORITY.md)**

How many integer vectors in dimension $r$ force a sum that vanishes modulo $n$ and survives modulo $n^2$? Each input vector must have at least one coordinate indivisible by $n$. You can choose any nonempty set of positions, even when several positions carry the same vector.

**For every prime power $n=p^a$ and all integers $a,r\ge1$, the exact threshold is**

$$
w_r(n)=2r(n-1)+1.
$$

At every length $N\ge w_r(n)$ you can choose positions so that all coordinates of the sum are divisible by $n$ and at least one is indivisible by $n^2$. At every smaller length a counterexample exists. This answers the prime-power case of [Li, Ling, Sun and Zhu's Question 3.1](https://arxiv.org/pdf/2610.19965v1#page=15). Their [fixed-size problem](https://arxiv.org/pdf/2610.19965v1#page=2) requires exactly $n$ terms. Its threshold can be larger, as the [five-term example](verification/README.md#two-changes-of-the-problem) shows.

## Try it modulo four

Take the seven integers $1,-1,2,-2,2,2,2$. Positions 4 and 5 both have residue 2. Add position 3 to each of them separately.

| Positions | Integer sum | Modulo 4 | Modulo 16 |
| --- | ---: | ---: | ---: |
| 3 and 4 | 0 | 0 | 0 |
| 3 and 5 | 4 | 0 | 4 |

The second choice works. A term such as 2 need not be a unit modulo 4. To see that six terms need not suffice, take three copies each of 1 and of $-1$. Every subset sum lies between $-3$ and $3$, so the only multiple of four it can give is zero.

In three dimensions use the same six terms on each coordinate axis. That gives a counterexample at 18. [Theorem 1](paper/paper.pdf) guarantees success at 19. In two dimensions modulo 25, the corresponding lengths are 96 and 97.

## How to check it

The key step is [the choice of one set of positions](formal/PPAnchor.lean) that can cancel **every** subset sum on its complement modulo $n$. The example above shows why having a common cancelling set matters. Equal residues on the complement would have to stay equal modulo the square if every zero sum lifted to zero.

From this directory run `python3 -I -B verification/examples.py` for the [small examples and counterexamples](verification/README.md). The [Lean guide](formal/README.md) gives a separate check of the general proof. The [first two statements](Statement.lean) express the least positive length and the equivalence for every length directly over integers.

[Credits and licenses](CREDITS.md) · [AI disclosure](../../AI_DISCLOSURE.md) · `prime-power-zero-sum-v1.0.0` · 30 December 2026
