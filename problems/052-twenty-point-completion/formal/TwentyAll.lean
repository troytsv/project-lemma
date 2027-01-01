import TwentyDeficit
import TwentyFit

namespace Twenty

open Finset

theorem near_of_packing {C : Family} (h : Packing C) (n : C.card = 39) :
    Near C :=
  ⟨h, n, degree_cases h n, deficient_card h n, full_filter_card h n⟩

/-- Degree eleven singles out the new row on the original labels. -/
theorem fortieth {C : Family} (h : Packing C) (n : C.card = 39) :
    (lows C).card = 6 ∧ lows C ∉ C ∧ Opt (insert (lows C) C) := by
  have q := near_of_packing h n
  have fits := missing_fits q
  have a := (addition_iff h n (lows C)).mpr ⟨rfl, fits⟩
  have b := (completion_iff h n (insert (lows C) C)).mpr ⟨rfl, fits⟩
  exact ⟨q.six, a.1, b.2⟩

theorem just_one {C : Family} (h : Packing C) (n : C.card = 39) :
    ∃! B : Row, B ∉ C ∧ Packing (insert B C) :=
  (unique_addition_iff h n).mpr (missing_fits (near_of_packing h n))

theorem unique_forty {C : Family} (h : Packing C) (n : C.card = 39) :
    ∃! D : Family, C ⊆ D ∧ Opt D :=
  (unique_extension_iff h n).mpr (missing_fits (near_of_packing h n))

end Twenty
