# Verification of C(40,12,2)=16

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

For the formal components use Lean 4.36.0 and mathlib commit `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. With a configured Lean executable and mathlib library path, run `python -B solution/replay.py --lean-only`. This treats warnings as errors and checks the axiom output against propext, Classical.choice and Quot.sound. In the full repository the Problem 001 formal directory supplies the pinned toolchain and manifest: after obtaining its pinned dependencies, run `lake env python3 ../../002-cover-40-12-2/solution/replay.py --lean-only` there. The archive can use any working installation of that same mathlib revision. An optional additional replay of the previous generic family lower bound requires the compiled Problem 001 Solution module. [Earlier module and pinned upstream release](https://github.com/troytsv/project-lemma/releases/tag/mills-14-v1.0.0)

[Structural run](replay.txt) · [Lean run](lean-replay.txt) · [Historical review](PRIORITY.md). The lower-bound proof is computer-assisted. The enumeration and its mathematical completeness arguments have independent executable checks; they have not all been encoded in Lean. Separate GPT-6.2 Sol review recalculated the final inequalities and inspected the small-core pruning, forest, family and construction. It did not audit every branch of the large-core certificates. No external human peer review has taken place.
