module

public import FourPoint003.Problem003

@[expose] public section

open FourPointRestrictedSums

theorem FourPoint003Comparator.sharp_reflections :
    FourPointSpec.fourPointReflectionBound ∧ FourPointSpec.sharpAtSeventeen ∧
      FourPointSpec.fourPointTopBand := by
  exact ⟨four_point_reflection_bound, sharp_at_seventeen, four_point_top_band⟩
