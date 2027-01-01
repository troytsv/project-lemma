# Selecting rotations of a binary subspace

**051 · [Article](https://troytsv.github.io/project-lemma/papers/051/) · [Paper](paper/paper.pdf) · [Verification](PUBLICATION.md) · [Citation](CITATION.cff)**

Which positions on a circle should we keep if a binary word can arrive after some of the positions have been lost?

At length 48, take the three parity checks in [Figure 1](paper/paper.pdf#page=2). One selection of 36 starts can lose any two and still cover every word. Another selection of the same size misses a word before anything is lost. Both selections have twelve starts in each residue class modulo three. [Try the four-bit example](GUIDE.md).

## How few positions suffice?

At length $n=3\cdot2^a$ with $a\ge0$, fix a codimension $1\le c\le\min(2^a,3)$. To survive the loss of any $h-1$ positions, for an integer $h\ge1$, the minimum is

$$3h\,2^{c-1}.$$

If this exceeds $n$, the guarantee is impossible. One subspace attains all the feasible minima for that $n,c$ with all $n$ rotated images distinct.

For a second family of examples the paper gives a test for **each particular selection**. Count the complete residue classes it contains for the specified divisor of $n$. This is exactly the fewest hits any word receives.

[Paper 048](https://troytsv.github.io/project-lemma/papers/048/) determines how many independent checks are possible when all shifts are available. This paper asks which shifts are needed once that number is fixed.

[Earlier work](PRIORITY.md) · [Formal statements](Statement.lean) · [Replay the proof](formal/README.md) · [Check the examples](verification/README.md) · [Contributions](CREDITS.md) · [AI disclosure](../../AI_DISCLOSURE.md)

Preprint `selecting-rotations-v1.0.0` · 1 January 2027
