# How many blocks of size twelve cover all pairs on forty points?

[Hexagon preprint](https://hexagonmath.org/abs/2612.04562v1)

The answer is **sixteen**. A block is a set of twelve points, and a pair is covered when both points belong to the same block. A known construction covers all 780 pairs with sixteen blocks. Problem 002 proves that every choice of fifteen blocks misses a pair. [Paper](paper/paper.pdf) · [Published version 2.0.6](https://github.com/troytsv/project-lemma/releases/tag/cover-40-12-2-v2.0.6)

## What happens at other scales?

Here $C(v,k,2)$ is the smallest number of blocks of size $k$ that cover all pairs of $v$ points. Scaling the forty-point problem gives the following values.

| Positive n | C(10n,3n,2) |
|---|---:|
| 1 | 17 |
| 2 | 16 |
| 3 | 15 |
| 4 | 16 |
| Every n ≥ 5 | 15 |

The proof checks seven constructions explicitly and combines their point patterns to cover larger scales. The values at n=2 and n=3 were already known. The forty-point result also gives the n=2 lower bound by doubling a hypothetical smaller cover. [Independent audit](family/README.md) · [Gordon, Kuperberg and Patashnik, Table 2](https://arxiv.org/html/math/9502238)

## How the proof works

Suppose fifteen blocks cover every pair. Each point has a *membership pattern*, the set of blocks containing it. The number of blocks containing a point is its *rank*. Counting these patterns reduces the possible coverings to finitely many cases. The proof rules them out and checks the sixteen-block construction directly. [Proof and case table](solution/README.md) · [Formal theorems](formal/Problem002.lean) · [Construction and earlier sources](family/README.md)

A point in exactly four blocks is called *low*. Why can a low membership pattern share three blocks with at most one other low pattern? [Pages 3–4](paper/paper.pdf#page=3) count the places left in the blocks through a low point. [Pages 12–13](paper/paper.pdf#page=12) explain why a single repeated low pattern would force exactly twenty low points. See the notes on [triple intersections](formal/TRIPLE-MATCHING.md) and [rank five](formal/RANK-FIVE.md) for the corresponding proof steps.

## Reproduce the result

Run `python -B solution/replay.py` from this directory for the computational proof. The Lean verification instructions list the pinned dependencies and the commands for checking all 42 theorem statements. [Lean verification](formal/VERIFICATION.md) · [Dependency map](formal/DEPENDENCIES.md) · [Publication record](PUBLICATION.md)

The earlier investigations explain how the proof developed. They include the [rank-four reduction](RANK-FOUR.md), [pivot analysis](anchor/README.md), [seven- to ten-pattern cases](checkpoint2/README.md), [five- and six-pattern cases](checkpoint3/README.md), and [remaining multiplicity cases](checkpoint4/README.md). The [search notes](search/README.md) record the construction attempts and their outcomes.
