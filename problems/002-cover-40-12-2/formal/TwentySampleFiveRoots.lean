import TwentySampleCleanOrbit
import TwentySampleCleanRoot

namespace CoverForty.TwentySample
open Finset Incidence SmallCore BranchPrice

private theorem clean_codes_subset : ∀ m ∈ firstFourCleanCodes, m ∈ cleanCodes := by
  decide +kernel

theorem firstFour_sample_at_representative {M : Prefix} (model : SampleModel 4 firstFour M) :
    ∃ r ∈ cleanRepresentatives, ∃ N : Prefix,
      SampleModel 4 firstFour N ∧ maskRow r ∈ N.toFinset := by
  obtain ⟨C, size, pool, inside⟩ := firstFour_clean_root model
  obtain ⟨T, ht⟩ := card_pos.mp (by omega : 0 < C.card)
  have hpool := List.mem_toFinset.mp (pool ht)
  obtain ⟨m, hm, rfl⟩ := List.mem_map.mp hpool
  exact sample_at_clean_representative model (clean_codes_subset m hm) (inside _ ht).1

theorem firstFour_exclusion_iff_five_roots :
    (∀ M : Prefix, ¬ SampleModel 4 firstFour M) ↔
      ∀ r ∈ cleanRepresentatives, ∀ M : Prefix,
        SampleModel 4 firstFour M → maskRow r ∉ M.toFinset := by
  constructor
  · intro excluded _ _ M model _
    exact excluded M model
  · intro branches M model
    obtain ⟨r, hr, N, root, present⟩ := firstFour_sample_at_representative model
    exact branches r hr N root present

#print axioms firstFour_sample_at_representative
#print axioms firstFour_exclusion_iff_five_roots
end CoverForty.TwentySample
