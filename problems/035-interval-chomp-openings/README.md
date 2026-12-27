# Winning Openings for Chomp on Interval-Generated Numerical Semigroups

**035 · [Read the article](paper/paper.pdf) · [Statement in Lean](Statement.lean)**

At offset ten, increasing the first generator by one can take the number of winning openings from zero to four. Increase it once more and exactly two openings win.

| First generator | Consecutive generators | All winning first moves |
|---:|---|---|
| 36 | 36 through 62 | None |
| 37 | 37 through 64 | 533, 535, 537, 539 |
| 38 | 38 through 66 | 529, 566 |

The moves are played on the nonnegative sums of the generators. A move at a positive point removes that point and every point above it by an allowed sum. Taking zero loses. At 37, for example, the difference between 539 and 533 is only six. Neither opening would erase the other, even though either is enough to win the game.

## Which offsets follow the conjecture?

Write the generator interval as $[a,2a-c]$, with $1\le c<a$. García-Marco and Knauer [asked whether the first player eventually wins precisely when both integers are odd](https://www.numdam.org/item/10.5802/alco.16.pdf#page=24), for each fixed $c$.

The answer is yes exactly for odd offsets and for $2,4$. For every legal offset the following table applies from $a=4c-3$ onwards. Each progression has step two.

| Offset | Odd $a$ | Even $a$ |
|---|---|---|
| Odd | $a,a+2,\ldots,2a-c$ | None |
| $2,4$ | None | None |
| $6$ | $11a-8$ | $16a-26$ |
| $8$ | None | $15a-33,16a-34$ |
| Even $c\ge10$ | $15a-2c-2,\ldots,15a-c-6$ | $15a-4c-1,16a-4c-2$ |

At each even offset from six on, the second player wins at $a=4c-4$. Starting the table even one size earlier would give the wrong winner. Individual parities can settle sooner. At six the odd formula already holds for all odd $a\ge15$.

## How can a very late opening be checked?

A move $x$ deletes $x+S$, where $S$ is the semigroup. For a late opening it is enough to keep the survivors above a cut and a test for whether a winning reply exists below the cut. The proof shifts the origin several times. A move in a strip omitted during a shift can still be legal. The proof gives a separate reply in that case. For instance, at $(37,10)$ the parity test by itself would miss the sole winning answer $486$ to $551$.

Start with Table 1 and the worked example in Section 3. Sections 4 and 5 explain when the previous move suffices to select a reply. Sections 6–10 give the reductions, including the exceptional offset eight. Sections 11 and 12 discuss the finite checks and how many first moves must be tested.

## Relation to earlier work

[005](https://troytsv.github.io/project-lemma/papers/005/) checked 22 individual games. [026](https://troytsv.github.io/project-lemma/papers/026/) refuted the conjecture at offset six by exhibiting a winning move for every odd $a\ge39$. The present theorem classifies every offset in one range and supplies all the winning moves, including uniqueness at six. [034](https://troytsv.github.io/project-lemma/papers/034/) concerns the computational difficulty of arbitrary numerical semigroups supplied by their gaps.

The formula allows $c$ to grow with $a$. A complete classification below the threshold and a general result with a fixed number of generators remain separate questions. The [verification record](PUBLICATION.md) identifies the proof sources and checks.
