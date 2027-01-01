# Completing 39 six-sets on twenty points

**052 · [Article](https://troytsv.github.io/project-lemma/papers/052/) · [Paper](paper/paper.pdf) · [Verification](PUBLICATION.md) · [Citation](CITATION.cff)**

Choose 39 sets of six points from a fixed set of twenty. No triple may occur twice. Which six points can you add as a new block?

**Count the occurrences of each point.** Exactly six points occur eleven times each. The other fourteen occur twelve times each. The six less frequent points form the only possible new block. Theorem 1 proves that they always fit together without repeating a triple.

One step earlier, the answer can depend on a single choice. Start with the same 37 blocks. In the [cube on page 4](paper/paper.pdf#page=4), adding `001` leaves a path to 40. Adding `000` instead leaves no legal move, even if you try blocks outside the cube. [Build both examples](GUIDE.md).

## When is the answer unique?

A completion keeps every block and reaches the maximum size of 40. Any 37 blocks determine at most one completion. Distinct maximum packings on the same labels can share **36** blocks, even when no permutation of the points takes one packing to the other.

For triples, [Paper 049](https://troytsv.github.io/project-lemma/papers/049/) asks for a completion covering every triple exactly once. Here even a maximum packing covers just 800 of the 1,140 triples.

[Earlier work](PRIORITY.md) · [Formal statements](Statement.lean) · [Replay the proof](formal/README.md) · [Check the examples](verification/README.md) · [Contributions](CREDITS.md) · [AI disclosure](../../AI_DISCLOSURE.md)

Preprint `twenty-point-completion-v1.0.0` · 1 January 2027
