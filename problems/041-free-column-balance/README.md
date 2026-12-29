# The cost of balancing free columns in constrained pairwise testing

**041 · [Paper](paper/paper.pdf) · [Theorem statements](Statement.lean) · [Earlier work](PRIORITY.md)**

Suppose a test suite must exercise every allowed pair of settings. One switch is completely independent of the other switches. Can you always leave it on in half the tests, up to rounding, without adding any tests?

**Six tests can force a four-to-two split.** Making the split as even as possible takes a seventh test. This answers [Serra et al., Conjecture 1](https://arxiv.org/pdf/2607.17083v1#page=21) in the negative. For a minimum suite of $N\ge 6$ tests, [Theorem 1](paper/paper.pdf#page=1) gives the sharp worst-case cost of balancing all the free switches at once.

$$
\left\lfloor\frac{N-1}{3}\right\rfloor\quad\text{extra tests}.
$$

For example, 100 tests become at most 133. One free switch already suffices to force the increase to 133.

## Try the six tests

Use two groups of four switches $A_1,\ldots,A_4$ and $B_1,\ldots,B_4$. If an A switch and a B switch are both on, their numbers must match. A ninth switch $U$ can always be on or off.

| Test | A settings | B settings | $U$ |
| --- | --- | --- | --- |
| All A | `1111` | `0000` | 1 |
| All B | `0000` | `1111` | 1 |
| Match 1 | `1000` | `1000` | 0 |
| Match 2 | `0100` | `0100` | 0 |
| Match 3 | `0010` | `0010` | 0 |
| Match 4 | `0001` | `0001` | 0 |

These tests cover every allowed setting on every pair of switches. Try changing the last zero in the $U$ column. You lose the only test with $A_4$ on and $U$ off.

Here is why rearranging the other tests cannot help. Each match requires a separate row. Turning on two A switches requires a fifth row, and turning on two B switches requires a sixth. With only six rows each $A_j$ can be on only in its match and the A row. Those two rows must disagree on $U$. The same reasoning for $B_j$ forces the A and B rows to agree, with all four matches opposite. Appending `0000 | 0000 | 1` gives three ones and four zeros.

## What scales

[Theorem 2](paper/paper.pdf#page=3) uses a graph to calculate both minima. A switch represents an edge. Two disjoint edges cannot both be on. For triangle-free simple graphs on at least five vertices with minimum degree at least two, each vertex accounts for one compulsory test. The extra tests pay for deleting enough vertices to two-color what remains. Balancing the free switch means the two remaining color classes must also be within one of each other. The graph in the table is the complete bipartite graph with parts of sizes two and four.

[The upper bound](paper/paper.pdf#page=5) works even with restrictions on several switches at once. It keeps every original row on the constrained switches and copies a selection of those rows. All free columns can then be rewritten with the same number of ones, rounded down from half, and a shared first-row one. The copies protect settings that would otherwise lose their last pairing with a zero.

A search restricted to those columns can miss the true optimum. The theorem bounds the potential cost of that restriction. It gives no runtime guarantee for a particular solver.

## Check the answer

Run these commands from this directory.

```sh
python3 -I -B verification/patterns.py
python3 -I -B verification/examples.py
```

The [first program](verification/patterns.py) checks all 512 binary rows. Only 70 are legal, and together they require 132 pair settings. It checks 1,024 ways to meet the six compulsory requirements in six tests, after ordering the rows by those requirements. The two solutions have two and four ones in $U$. The [second program](verification/examples.py) checks further graph and matrix examples. The [Lean guide](formal/README.md) explains how to replay the general proofs.

[Credits and licenses](CREDITS.md) · [AI disclosure](../../AI_DISCLOSURE.md) · `free-column-balance-v1.0.0` · 29 December 2026
