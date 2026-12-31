# Zero sums modulo prime powers with a second test

**043 · [Paper](paper/paper.pdf) · [Theorem statements](Statement.lean) · [Earlier work](PRIORITY.md) · [Verification](PUBLICATION.md)**

Test the first coordinate of an integer pair modulo 2 and the second modulo 4. Each pair in your list must fail at least one test. With **nine pairs** you can always choose a nonempty set of positions whose sum passes both tests but fails at least one of the stronger tests modulo 4 and 8. Eight pairs can fail. Take one copy each of $(1,0)$ and $(-1,0)$ and three copies each of $(0,1)$ and $(0,-1)$.

Change 8 to 12 and **no length suffices**. Repeat $(0,6)$ as often as you like. Every sum passing the first two tests uses an even number of copies, so it passes the second two as well.

## When is there a threshold?

Let the first moduli be $n_j=p^{a_j}$ for a single prime $p$ and nonnegative integers $a_j$. Use any finite number of coordinates and arbitrary positive second moduli $q_j$. Each vector must be nonzero under the first test. A sum on a nonempty set of positions must vanish in every coordinate under the first test and survive in at least one under the second.

There is a threshold exactly when $pn_j$ divides $q_j$ at each coordinate with $n_j>1$. The least guaranteed length is then

$$
1+2\sum_j (n_j-1).
$$

In particular, taking all $r$ first moduli equal to $n=p^a>1$ and second moduli $n^2$ gives $w_r(n)=2r(n-1)+1$, the prime-power case of [Li, Ling, Sun and Zhu's Question 3.1](https://arxiv.org/pdf/2610.19965v1#page=15). This recovers the [first edition](https://github.com/troytsv/project-lemma/releases/tag/prime-power-zero-sum-v1.0.0). Different primes in the first test remain outside the theorem.

## What if some entries must be divisible by extra powers of the prime?

In the first test at position $i$ and coordinate $j$, require membership in the multiples of $p^{v_{ij}}$ modulo $n_j$. Under the threshold condition above, an avoiding list exists exactly when this assignment is possible.

* Give each coordinate two budgets of $n_j-1$, one per sign.
* Assign each position to one coordinate and one sign. Charge it $p^{v_{ij}}$ there. Neither budget may be exceeded.

For example, with first modulus 4, second modulus 8 and all terms even, three positions cost six. Each budget of three holds only one position of cost two. Success is therefore guaranteed at length three. At length two, $(2,-2)$ avoids success and $(2,2)$ succeeds. The criterion decides **whether an avoiding list exists**, even when some other allowed list of that length succeeds.

## How to check it

[Theorem 1](paper/paper.pdf) treats homomorphisms of abelian groups. Its proof uses [two nonvanishing products](formal/TTOpposite.lean) to divide the positions of any avoiding list into two parts. [Theorem 4](formal/TTPrinted.lean) accounts for the cost of each position.

Run `python3 -I -B verification/examples.py` here for the [small examples and counterexamples](verification/README.md). The [Lean guide](formal/README.md) gives a separate replay of the general proof.

[Credits and licenses](CREDITS.md) · [AI disclosure](../../AI_DISCLOSURE.md) · `prime-power-zero-sum-v2.0.0` · 31 December 2026
