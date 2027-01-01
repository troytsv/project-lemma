# Completion and agreement on twenty points

## The size bounds

Write a block as a binary word with a one at each of its six points. Two such words that share $j$ points have Hamming distance $12-2j$. Thus forbidding a repeated triple is equivalent to requiring minimum distance eight.

Best, Brouwer, MacWilliams, Odlyzko and Sloane list the relevant maxima in Table II C on page 83 of *Bounds for binary codes of length less than 25*, IEEE Transactions on Information Theory **24** (1978), 81–93, doi:10.1109/TIT.1978.1055827. The [CWI report](https://ir.cwi.nl/pub/6624/6624D.pdf) has different pagination. At weight six the maxima on nineteen and twenty points are 28 and 40. At weight five the maximum on nineteen points is twelve.

Separate the blocks according to whether they contain a given point, then erase that coordinate. At size 39, the two bounds on nineteen points force each degree to be eleven or twelve. Counting the incidences now determines the only possible addition. It still takes a proof to show that no three of its points occur together in an old block. [Section 2](paper/paper.pdf#page=2) gives that proof and derives the bounds it uses directly.

## The switch and the uniqueness question

The [author’s online version of Brouwer’s *The Witt designs, Golay codes and Mathieu groups*](https://aeb.win.tue.nl/preprints/Witt.pdf#page=13) lists five exceptions to uniqueness on pages 13–14. The entry for forty six-sets on twenty points is outside that list. On page 14 the argument for that entry separates eighty six-sets by their four initial coordinates in the longer code and excludes a selection from both classes.

The [two examples](GUIDE.md#two-choices-for-block-38) give different answers to a relabelling-invariant question. Is there a set of odd size meeting every block evenly? One packing has a five-point witness. Six blocks of the other packing rule out every such witness. Thus the entry of size 40 is not unique up to coordinate permutation. The zero-or-two intersection conclusion in the same source holds for both packings.

[Brouwer and Polak, Section 5.1, equation (11)](https://ir.cwi.nl/pub/30365/30365.pdf#page=9) use coset switches in a classification of 256-word codes with distances divisible by four. Section 5 of our paper explains how the four-block exchange arises in a weight-six layer. We use this earlier construction. The distinction between the two forty-block families follows from their own point incidences.

## How much can two optima share?

The exchange preserves every pair count. The minimum volume of a nonempty trade of strength two is four, by [Ghorbani, Kamali, Khosrovshahi and Krotov, Lemma 4](https://www.combinatorics.org/ojs/index.php/eljc/article/view/v27i1p29). That result gives the upper bound of 36 common blocks when all pair counts agree.

Pair counts can change even under a relabelling. In the plain example, exchanging points 1 and 5 takes the count on the pair $\{1,2\}$ from four to three. [Section 3](paper/paper.pdf#page=3) proves the same upper bound for arbitrary distinct optima on the given points, using the behaviour of a point on just one lost block.

These comparisons concern the results used in the proofs. We make no claim of historical priority or classification of all optima.
