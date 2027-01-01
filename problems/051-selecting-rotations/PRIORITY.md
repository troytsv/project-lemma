# Which rotations must be kept?

[Paper 048, Theorem 1](https://github.com/troytsv/project-lemma/releases/tag/cyclic-rotations-v1.0.0) gives the largest codimension possible at length $3\cdot 2^a$ when all shifts are available. We use its upper bound and short construction. We choose the available starts **before** seeing the word or the erasures.

## What comes from earlier work?

- Aaronson, Groenland and Johnston, [Theorems 2.1 and 2.5](https://arxiv.org/abs/1903.10613v3), give the product construction and a single-check criterion. Their proof already supplies three positions for a covering hyperplane at these lengths. Summing coordinates modulo a shorter length also gives a way to repeat a short cover, with coincident images.
- Cameron, Ellis and Raynaud, [Lemmas 2 and 3](https://arxiv.org/abs/1810.03485v3), give the odd-length codimension-two construction and the use of spaced coordinates. The length-48 example on [page 2](paper/paper.pdf#page=2) uses this spacing. Its three masks are those of 048, Section 3, translated by eight modulo twelve and taken in reverse order.
- The [cyclic code interpretation](https://arxiv.org/abs/2607.02239v1) of Li and Yuan, Theorem 5.2, relates coverage to zero coordinates. A different comparison allows arbitrary subspaces. [Khare, Theorem 1.2](https://arxiv.org/abs/0803.2746v4) gives nine for ordinary coverage at length 48 and codimension three.

## What is proved here?

Theorem 1 forces a separate quota in each residue modulo three. For each residue there is a coset that only positions in that residue can serve. The fraction covered there by each such position is $2^{1-c}$. Summing the three quotas gives the optimal total. A single subspace attains all feasible totals with a full orbit.

Theorem 2 gives the exact minimum hit count of **every subset of positions** for the constructed spaces. At length 48 and codimension three one needs twelve positions for ordinary coverage with one space and all forty-eight with another. Lemma 4 characterizes the jumps for the three-check construction used in the proof.

These results leave open here the full list of minimum selection sizes across all full orbits at fixed length and codimension. The literature comparisons describe the sources checked for this paper. We make no claim of historical priority.

[Paper](paper/paper.pdf) · [Proof map](formal/README.md) · [Contributions](CREDITS.md)
