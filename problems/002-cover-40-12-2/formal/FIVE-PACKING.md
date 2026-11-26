# Exact-five reduction

Lean proves that in every full fifteen-block pair covering of forty points with exactly five doubled rank-four types, the original five types, after a single permutation of the blocks, are one of two explicit sets of rows. Each row is a bitmask on block indices 0 through 14.

| Remaining geometry | Five masks |
|---|---|
| Three | 170, 212, 263, 537, 1121 |
| Four | 195, 269, 534, 1066, 2097 |

This is a necessary condition. The conventional replay rules out both remaining geometries, but their complete exclusions still need Lean proofs. In the unrestricted problem the [seven-type bound](SEVEN-BOUND.md) and the earlier two-type lower bound leave counts two through six after padding. Padding may change the rank-four types.

## Dependency map

1. [Physical selection](SmallCoreSelect.lean) retains both physical copies of each doubled type in the twenty-low sample. For exactly five doubles it supplies ten additional **distinct** low masks. Each of these intersects every other row. Its total excess against the other points is at most five. The version including its own row has budget eight.
2. [Normalization](ExactCountNormalize.lean) and the [five-row catalogue](FiveSurvivors.lean) transport the original points and block labels. Forgetting the distinguished pair in nine marked rows yields four unmarked possibilities.
3. The second possibility has even coordinate incidence at every block and violates [five-row parity](FiveParity.lean). In the first possibility the ten remaining singletons must come from a [pool of 132 masks](FivePackingRoot.lean).
4. The [packing proof](FivePackingProgram.lean) either excludes a row by an explicit local obstruction, splits on a stabilizer orbit, or upper-bounds the number of possible rows by incompatible groups. On the positive side of a split an explicit permutation brings the selected orbit member to its representative. On the negative side the whole orbit is absent. Each of the 96 permutations used preserves the protected rows and the state required by its split. There are 747 splits, 446 incompatible-group leaves, and 302 insufficient-pool leaves.
5. [The physical contradiction](FivePackingExclusion.lean) connects the accepted root to an actual covering. The [public theorem](FiveSurvivors.lean) gives an embedding of ten distinct points and exhibits the permutation of the input covering. The independently written proposition in [PublicationSpec](PublicationSpec.lean) uses the two literal arrays.

## Reproduction

From the Problem 002 directory, with Python 3.10 or later, run the following commands with a writable scratch directory. The scratch certificate contains no random choices. Differences in platform newline translation can change its byte hash.

```text
python -B checkpoint3/five_core_packing.py scratch/tree.json
python -B checkpoint3/verify_five_packing.py scratch/tree.json
python -B checkpoint3/lean_packing_conflicts.py scratch/tree.json scratch/FivePackingConflicts.lean
python -B checkpoint3/lean_packing_program.py scratch/tree.json scratch
```

On Windows the regenerated certificate SHA-256 was `36a73a63697826060d1f204b2ec3b24e34240506b6a5bf145949a586caaaf873`. The independent verifier visited all 1,495 nodes and made 5,807 distinct packing tests in 0.094 process CPU seconds. Removing the root's transport witnesses produced the expected rejection. All nine regenerated Lean sources matched the repository sources after normalizing line endings. There are 2,114 distinct inclusion-minimal explanations among the pruning tests. The checked split program uses only the three standard axioms allowed by the publication gate. The positive inventory passed 21 contracts out of 24. The complete inventory still blocks on the unrestricted lower bound, the exact value, and the family theorem.

For the pinned Lean environment use [the rebuild instructions](VERIFICATION.md). To independently check the exported theorem and its transitive dependencies with the compiled modules on `LEAN_PATH` and the two checker binaries on `PATH`, run:

```text
python -B formal/replay_marked_exports.py --theorem FiveSurvivors CoverForty.CoreExtend.exact_five_survivors
```

## Transfer and limits

An independent Lean4Lean replay of the exact-five theorem checked 14,869 declarations in 171.1 seconds. The proof export occupied 70,135,377 bytes.

Adding the already proved triple-matching condition eliminates all ten-singleton selections for the two remaining geometries in an ordinary search. The respective trees have 3,877 and 7,351 nodes. The two searches took 1.34 and 2.47 process CPU seconds. The [replay](../checkpoint3/five_matching_probe.py) uses only matching and the basic budgets. Lean has [checked the fork-witness rule](MatchingWitness.lean) and its rejection of the two explicit controls below. Certification of these two exhaustive trees is still pending.

Basic excess, intersection and capacity tests alone leave a ten-singleton packing in each remaining geometry. Concrete controls in the order of the table are `2092 4121 10369 8289 2124 6273 18561 16391 2098 2130` and `4184 432 8280 1172 16472 680 2188 4196 8292 16484`. These are partial low populations. Neither certifies any fifteen-block covering.

The [light-column theorem](TripleLight.lean) supplies the omitted structural pruning. Write the two overlapping types as a common triple of columns plus distinct columns a and b. If p physical points belong to all three common columns, their union contains at most p + 3(12−p) points. All remaining points must belong to both a and b to meet the chosen pair. Thus at least 4+2p points belong to both columns. A rank-four point in their intersection would have at least six other points contributing excess as soon as the intersection has size seven, exceeding its five-unit budget. When p is at least two, each differing column contains at most 8−2p low points. This covers an ordinary pair (at most four lows per column) and a pair with a repeated type (at most two). The combinatorial restrictions were already used in the project's fourth checkpoint. Their formal proof now applies to arbitrary indexed covers with block capacities at most twelve. Historical priority remains uncertain as recorded in [the source audit](../checkpoint3/NOVELTY.md).

The [six-type study](../checkpoint3/six_boundary_probe.md) gives a separate rank-five boundary obstruction and measures its effect. A direct 79 MB SAT proof and an ungraded seven-type price tree were costlier to transfer into the kernel. The ungraded seven-type experiment was interrupted after approximately seventeen minutes and replaced by the [graded proofs](SEVEN-BOUND.md). Future discovery budgets should include proof-checker runtime and the cost of proving coverage of the initial search pool.
