import CutSides
import CutMarginals
import CutFibers

namespace Design16.GoodCuts
open Finset Bisection

theorem total_price (D : Family) (hd : Design D) : (∑ S ∈ sides, price D S) = 23520 := by
  obtain ⟨m0,m1,m6,m7⟩ := CutMarginals.design_sum_hist_four D hd
  apply total_of_parts D hd
  · exact_mod_cast m0
  · exact_mod_cast m1
  · exact_mod_cast m6
  · exact_mod_cast m7
  · exact fun S _ => CutFibers.physical_ordered_weight_erase D S

theorem many (D : Family) (hd : Design D) : 735 ≤ (rooted D).card :=
  many_of_total D hd (total_price D hd)

theorem adjacent (D : Family) (hd : Design D) :
    ∃ S ∈ rooted D, ∃ T ∈ rooted D, S ≠ T ∧ ((S ∩ T).card = 7 ∨ (S ∩ Tᶜ).card = 7) :=
  adjacent_of_many D (many D hd)

end Design16.GoodCuts
