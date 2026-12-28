# Reflections of Six Progression-Free Points in Prime Fields

How few different points can you get by reflecting each of six points about each of the six? Work modulo a prime p. Require six distinct points with no nontrivial three-term arithmetic progression. Count the distinct values of 2a−b for all ordered pairs, including a=b.

**Such sets first exist at p=19. The minimum settles at 26 from p=53. Exactly four shapes attain it from p=71.** Two sets have the same shape if translation and nonzero scaling carry one to the other. At 67 a fifth shape still ties the minimum. At 47 the minimum is only 25.

[Paper](paper/paper.pdf) · [Paper checks](paper/BUILD.md) · [Worked examples](GUIDE.md) · [Every class below 71](checks/prime/EXCEPTIONS.md) · [Theorem statements](Statement.lean) · [Proof map](solution/CLAIMS.md) · [Reproduction](formal/VERIFICATION.md)

Table 1 counts only shapes that attain the minimum. Modulo 23, for example, {0,1,3,4,11,16} gives 21 values and {0,1,3,4,9,10} gives 22. Both sets avoid progressions. Only the first contributes to the count of one minimizing shape.

## What deletion guarantees

For a progression-free set of six integers or six points in any prime field, at most 27 reflection values guarantee that some five-point subset gives at most 21. Both constants are best possible **uniformly over prime fields**. At 37 the best deletion can leave 21 values from 27. At 43 a set with 28 values leaves 22 however we delete one point. See the [endpoint proof](formal/ExactContract.lean).

## The four stable shapes

For every prime p≥71 there are exactly 5p(p−1)/2 minimizing subsets. They are all affine images of the four integer examples below, reduced modulo p. The [earlier integer paper](https://github.com/troytsv/project-lemma/releases/tag/six-point-reflections-v1.0.1) proves the integer classification without a diameter bound.

| Representative | Consecutive gaps |
| --- | --- |
| {0, 1, 3, 7, 9, 12} | 1, 2, 4, 2, 3 |
| {0, 1, 4, 6, 9, 10} | 1, 3, 2, 3, 1 |
| {0, 2, 3, 7, 8, 10} | 2, 1, 4, 1, 2 |
| {0, 2, 5, 6, 9, 11} | 2, 3, 1, 3, 2 |

[Prime classification](formal/PrimeReflections.lean) · [Deletion theorem](formal/SharpDeletion.lean) · [Integer theorem](formal/Reflection019.lean) · [Priority and scope](solution/PRIORITY.md) · [Edition history](PUBLICATION.md)

Historical priority remains open to correction.
