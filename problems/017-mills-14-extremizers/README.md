# Uniqueness at the First Mills Number on Fourteen Vertices

Colin Barker covered every pair of 69 points with fourteen blocks of size 21. Record each point by the set of blocks that contain it. These sets form fourteen distinct nonempty patterns, any two of which meet. [Barker’s construction in the La Jolla Coverings Repository](https://doi.org/10.5281/zenodo.24119701)

[Problem 001](https://github.com/troytsv/project-lemma/releases/tag/mills-14-v1.0.0) established the optimum. Problem 017 determines all cases of equality. Give nonempty pairwise intersecting subsets of fourteen vertices nonnegative weights. The load of a vertex is the sum of weights on sets containing it. If every load is at most one and the total weight is $23/7$, one permutation identifies the positive support with Barker’s patterns. Nine four-edges have weight $5/21$, two four-edges have weight $3/21$, and three five-edges have weight $6/21$.

For $N>0$ points with nonempty pairwise intersecting patterns, suppose each of the fourteen blocks contains at most $7N/23$ points. Then $N=69k$ for a positive integer $k$. Every such covering comes from making $k$ copies of each of Barker’s points, up to permutations of blocks and points. Conversely, each replication has block size $21k$.

Figure 1 gives a pattern of price 21. Equation (4) tests only sets that meet every Barker pattern. Of the 16,384 possible sets, 9,002 pass this test. Among them, the fourteen sets of price 21 are precisely Barker’s patterns. This rules out any further positive edges at equality.

The [four Lean statements](Statement.lean) cover the unit-capacity and probability normalizations, the multiplicities under one block permutation and the converse replication. Corollary 2 matches points within each pattern. [Verification](formal/VERIFICATION.md) · [Proof](formal/Mills017/Classification.lean) · [Contracts](formal/theorem-contracts.json) · [Independent check](checks/check_barker.py) · [Prior work](solution/PRIORITY.md)

[Version 1.0.6](https://github.com/troytsv/project-lemma/releases/tag/mills-14-extremizers-v1.0.6) (28 December 2026) · [Manuscript](paper/paper.pdf) · [Citation](CITATION.cff) · [Publication record](PUBLICATION.md)
