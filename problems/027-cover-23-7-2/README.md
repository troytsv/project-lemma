# Covering All Pairs of 23 Points with Seven-Element Sets

[Paper](paper/paper.pdf) · [Article](https://troytsv.github.io/project-lemma/papers/027/) · [Theorem statements](Statement.lean) · [Reproduction guide](checks/README.md) · [Prior work](PRIORITY.md) · [Verification record](PUBLICATION.md)

**Covering all 253 pairs of 23 points takes exactly 16 sets of size at most seven**, so $C(23,7,2)=16$. On 22 points, 13 sets suffice. Even with 14 or 15 sets the maximum stays at 22 points.

## What one extra place buys

Two sets in the [known covering](checks/blocks.json) on 23 points share the six points 5, 9, 13, 15, 19 and 23. Block 11 adds 4 and block 14 adds 14. Replace those two blocks with their union and every pair stays covered. That gives 15 blocks, one of size eight. Theorem 1 rules out *every* way of fitting the pairs into 15 blocks of size seven, even if all the blocks can change.

## How the proof works

Number the 15 blocks. Write the block numbers containing each point as a row. Two points are covered together exactly when their rows intersect. Each point needs at least four appearances to meet its 22 partners. With just 105 places in all, at least ten points must occur exactly four times.

A point in four full blocks meets 24 partners counted with repetition. Only two meetings can be repeats. This restricts the possible layouts of the four-appearance points to 568 up to relabelling. The paper gives two ways to finish each layout. On pages 4–6 one layout illustrates both the recursion and the integer inequalities. Figure 1 shows why checking the block sizes alone can miss an uncovered pair.

From this directory, with Python 3.10 or later, run

```sh
python3 -B checks/verify.py --direct
```

This uses the standard library and no certificate file. The [reproduction guide](checks/README.md) explains the second calculation, the separate C check and the Lean proof from sets of points. The [eight statements](Statement.lean) include the distinct seven-element constructions and the single eight-element exception.

The known upper bound appears in [Gordon, Kuperberg and Patashnik, Table 2 and key](https://arxiv.org/pdf/math/9502238v1#page=6). The contribution here is excluding 15 blocks. For the general inverse problem, see [fourteen blocks](https://github.com/troytsv/project-lemma/releases/tag/fourteen-block-deficits-v5.0.4) and [fifteen blocks](https://github.com/troytsv/project-lemma/releases/tag/fifteen-block-coverings-v1.0.4). The latter formula is proved for capacities at least 27. This paper determines a single smaller capacity.
