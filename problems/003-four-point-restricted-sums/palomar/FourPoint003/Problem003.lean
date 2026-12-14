module

public import FourPoint003.PointBound
public import FourPoint003.StatementBridge

@[expose] public section

namespace FourPointRestrictedSums

theorem four_point_reflection_bound : FourPointSpec.fourPointReflectionBound := by
  intro p _ hp B hB hAP
  rw [← reflectionSet_eq_spec]
  exact reflectionExpansion point_bound p hp B hB ((disjoint_reflectionSet_iff_spec B).2 hAP)

theorem four_point_top_band : FourPointSpec.fourPointTopBand := by
  intro p _ A B hk hB hcrit hrange
  rw [← ordinarySum_eq_spec]
  rw [← restrictedSum_eq_spec] at hcrit
  exact topBandImpossible (fun hp C hc hd => reflectionExpansion point_bound p hp C hc hd)
    A B hk hB hcrit hrange

theorem sharp_at_seventeen : FourPointSpec.sharpAtSeventeen := by
  unfold FourPointSpec.sharpAtSeventeen
  dsimp only
  rw [← reflectionSet_eq_spec, ← disjoint_reflectionSet_iff_spec]
  decide +kernel

end FourPointRestrictedSums
