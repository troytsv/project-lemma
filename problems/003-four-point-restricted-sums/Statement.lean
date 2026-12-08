import Specification

/-!
# Problem 003 · referee statements

These propositions state the exact contracts. Each comment identifies
the corresponding theorem in the proof sources under `formal/`.
This file declares propositions only. Imports may also contain proofs.

See `formal/Specification.lean` for the literal statements
`fourPointTopBand`, `fourPointReflectionBound`, and `sharpAtSeventeen`.
-/

set_option warningAsError true

namespace RefereeStatement

/-- Proof: `FourPointRestrictedSums.four_point_top_band`. -/
def claim_four_point_top_band : Prop :=
  FourPointSpec.fourPointTopBand

/-- Proof: `FourPointRestrictedSums.four_point_reflection_bound`. -/
def claim_four_point_reflection_bound : Prop :=
  FourPointSpec.fourPointReflectionBound

/-- Proof: `FourPointRestrictedSums.sharp_at_seventeen`. -/
def claim_sharp_at_seventeen : Prop :=
  FourPointSpec.sharpAtSeventeen

end RefereeStatement
