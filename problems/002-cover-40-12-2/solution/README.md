# Proof of the forty-point covering result

The following map explains the conventional argument. The [end-to-end dependency audit](../formal/DEPENDENCIES.md) records the current formal status of each implication. Lean verifies the principal equality by an independent certified twenty-point sample argument.

The [paper](../paper/paper.pdf) proves that fifteen blocks are impossible and gives the exact ratio family. It first reduces an arbitrary putative covering to at most one doubled four-type, at most six pairs meeting in three coordinates, and 20–23 rank-four points. It then uses all rank-four points and sufficiently many rank-five points together in one centered Gram matrix. Weighting the rank-five rows by 13/70 cancels the unknown cross excess. The upper construction predates the project.

## What establishes each step

| Mathematical step | Evidence |
|---|---|
| Rank-four multiplicity at most two; distinct doubled types meet exactly once; at most ten doubled types | [Proof and nine-block bipartite obstruction](../RANK-FOUR.md), [Lean theorem on arbitrary cross covers](../formal/Bipartite.lean) |
| Matching of distinct types intersecting in three coordinates | [Pivot argument and exhaustive forced-block layouts](../anchor/README.md) |
| Seven through ten doubled types and one six-type class excluded | [Isomorphism catalogues](../checkpoint2/enumeration/README.md), [integer certificates and verification](../checkpoint2/CERTIFICATES.md), [affine cases](../checkpoint2/affine-audit/README.md) |
| Five through six, then two through four doubled types excluded | [Five/six proof](../checkpoint3/README.md), [smaller-core covering and rank argument at the twelve-point boundary](../checkpoint4/MARKED-SUPPORTS.md), [exhaustive replay receipt](replay.txt) |
| At most six physical triple-intersection pairs and at most 23 low points | [Forest exchange and charge](../checkpoint4/EXCHANGES.md). A forest has at most five edges and at most one counts twice. The centered rank-four inequality then excludes 24 and above. [Checked arithmetic implication](../checkpoint4/ForestSlots.lean) |
| Every remaining case excluded | [Weighted frame inequality in Lean](Frame.lean) and [checker using independently scaled, integral intersection coefficients](verify_frame.py). The paper derives the moment bounds from memberships. The Python checker tests every integer cross-excess budget under the structural limits. |
| Sixteen blocks suffice | [Lean construction with all pairs](Witness.lean), separately reconstructed from the historical six-subsets by the [Python witness verifier](../family/verify.py) |
| Ratio family at all positive integers | [Family argument and historical sources](../family/README.md). [Lean construction](Family.lean) builds actual blocks at scale three and every scale at least five. The [existing family lower theorem](../formal/Checkpoint.lean) imports Problem 001. Doubling at scale two transfers the forty-point lower bound. |

## Reproducing the proofs

With Python 3.10 or later and Node.js (tested with 24.22.3), run `python -B solution/replay.py` in the Problem 002 directory. All proof branches run to exhaustion or check an exact integer certificate. The full computational proof replay takes approximately six minutes on the project computer. Positive and corrupted-certificate controls are in the replay. The historical checkpoints also preserve incomplete searches and heuristic runs. They play no role in the final lower bound. For just the new arithmetic and explicit witnesses run `python -B solution/verify_frame.py` and `python -B family/verify.py`.

The [Lean reproduction instructions](../formal/VERIFICATION.md) give the commands for checking the formal sources and all 42 theorem statements. The build uses Lean 4.36.0 and the Mathlib commit pinned by Problem 001. After building those dependencies, `python -B solution/replay.py --lean-only` runs the formal checks via Lake.

The conventional enumeration and formal proofs use different reductions in places. The [dependency map](../formal/DEPENDENCIES.md) and [final theorem audit](../formal/FINAL-AUDIT.md) identify what each proof uses. [Structural replay](replay.txt) · [Earlier Lean replay](lean-replay.txt) · [Prior work](PRIORITY.md)
