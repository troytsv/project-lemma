# Three checks for cyclically covering binary subspaces

**048 · [Article](https://troytsv.github.io/project-lemma/papers/048/) · [Paper](paper/paper.pdf) · [Verification](PUBLICATION.md) · [Citation](CITATION.cff)**

A binary word is written on a circle. Can we turn the circle so that several parity checks all give zero? We can pick a different turn for each word, but we have to use the same turn for every check on that word.

## How many independent checks?

For words of length $n=3\cdot 2^a$ with $a$ a nonnegative integer, the largest number is $\min(2^a,3)$. In other words, the largest codimension of a binary linear subspace whose cyclic shifts cover the whole space is **one at length three, two at six and three from twelve onwards** in this family. Aaronson, Groenland and Johnston singled out the sequence starting $1,2,3,3$ in their [discussion before Problem 7.3](https://arxiv.org/pdf/1903.10613v3#page=34).

## Why moving one check matters

At length six take the parity of positions zero and two. For a second check, add the same parity three positions farther around the circle. Each check separately has a zero on some rotation of every word. Yet the word 110000 defeats the pair. Moving the second check two positions changes the answer for this word and makes the pair work for all 64 words. [See the six readings](GUIDE.md).

The proof assigns a level and a residue modulo three to every nonzero parity check on a covering subspace. Checks at different levels must use different residues. This limits the number of independent checks even as the word gets arbitrarily long. [The proof map](PUBLICATION.md) connects that argument and the construction attaining the bound to the [Lean statements](Statement.lean).

[Earlier work](PRIORITY.md) · [Replay the proof](formal/README.md) · [Check the examples](verification/README.md) · [Contributions](CREDITS.md) · [AI disclosure](../../AI_DISCLOSURE.md)

Preprint `cyclic-rotations-v1.0.0` · 1 January 2027
