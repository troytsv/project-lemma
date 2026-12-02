# The remaining two five-row geometries

A fifteen-block cover with block sizes at most twelve exists if and only if one of the two five-row systems below extends to a full fifteen-block cover. The five rows represent distinct physical points. An integer is the membership mask of a point, with bit zero denoting the first block.

| Five masks | Two doubled types | Three doubled types | Four doubled types |
|---|---:|---:|---:|
| 170, 212, 263, 537, 1121 | 3 | 3 | 2 |
| 195, 269, 534, 1066, 2097 | 3 | 3 | 2 |

The entries count surviving catalogue markings. The two extension questions may overlap as feasibility problems. The forward implication enlarges each original block to twelve, transports the original points by a common relabeling of blocks, and reorders the selected five points. For the reverse implication the supplied extension already is an admissible cover. The public statement retains all forty points, all 780 pair requirements and arbitrary indexed blocks. None of the sixteen marked extension exclusions has yet been joined to the principal Lean theorem. [Independent specification](PublicationSpec.lean) · [Three contract proofs](PencilSixteenContract.lean)

## Removing the last three pencil markings

Four physical point types join one block to four disjoint triples of other blocks. Every exterior rank-four point uses one block in each triple. In the three remaining pencil markings precisely one exterior type has a twin, and every other repeated type is one of the four rays. Relabel its four symbols to zero. Its twin consumes three of its five excess incidences. Hence at most two distinct other words agree with it twice. The number of exterior points of rank four exceeds the number of distinct words by exactly one. The prior bound of eight words and the minimum of eight such points leave seven or eight words. [Physical multiplicity and excess](PencilTransversePhysical.lean) · [Prior word bound](PENCIL-WORD-BOUND.md)

* With seven words all twelve points of the common block have rank four. Their intersections require at least four distinct pairs of petal symbols that hit each word exactly once. The spare-block argument prevents counting multiple occurrences of the same pair as different requirements. The exhaustive rooted word calculation gives at most two such pairs.
* With eight words every two-symbol hitting pair lies entirely on one ray. Applying this to the regular common-block points forces symbols to be omitted on two distinct rays. The mixed-alphabet bound for such omissions is seven.

Lean proves the completeness of the search over all words, neighbor compatibility, budget pruning and the relation between its endpoint lists and actual two-element hitting sets. Concrete seven- and eight-word positive controls attain the respective endpoint-pair bounds of two and one. The proof uses kernel reduction. An independent conventional traversal counted 4,672 and 512 labeled rooted word families. Those counts are reproducibility evidence. [Census](PencilPairCensus.lean) · [Positive controls](PencilPairControls.lean) · [Arbitrary root](PencilPairCensusRelabel.lean) · [Common-block argument](PencilSevenCenters.lean) · [Physical exclusion](PencilTransverseExclusion.lean) · [Marked transfer](PencilTransverseMarked.lean)

## Verification scope

Lean 4.36.0 accepted the sixteen-layout reduction, the two-geometry equivalence and the physical pencil exclusion against separately written statements. The restricted run passed 32 contracts. This stage preceded the [final proofs](Problem002.lean) of the unrestricted lower bound, the exact value at scale four, and the full ratio classification. The sixteen-block witness, every other positive scale and the separate scaled bipartite classification already pass.

The alternate Lean4Lean kernel replayed the physical exclusion and all its dependencies. The 63,628,194-byte proof export had SHA-256 `631bbeb7438d703cde79a294a6ebed0b2d93c10c59a30d3de66e4badee837d35`; the checker accepted 14,097 declarations in a 40.8-second export-and-check run. To repeat, use the pinned toolchain and the compiled module path from the [verification guide](VERIFICATION.md).

```sh
python replay_marked_exports.py --theorem PencilTransverseExclusion CoverForty.PencilRows.no_transverse_pencil
```
