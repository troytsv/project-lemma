import CutDensity
import GoodCuts

namespace Design16.GoodCuts
open Finset Bisection

theorem adjacent_density (D : Family) (hd : Design D) :
    400 ≤ ((rooted D).offDiag.filter (fun p =>
      (p.1 ∩ p.2).card = 7 ∨ (p.1 ∩ p.2ᶜ).card = 7)).card := by
  apply CutDensity.physical_adjacent_density (rooted D) D
  · exact fun _ h => (mem_powersetCard.mp (mem_filter.mp h).1).2
  · exact fun _ h => (mem_filter.mp h).2.2
  · exact many D hd
  · exact hd.1
  · have h := lower D hd ∅ (by decide)
    simp [through] at h
    change D.card = 80 at h
    omega
  · intro S hs U hu hc
    have hg := (mem_filter.mp hs).2.1.1
    have zero0 : hist D S 0 = 0 := by omega
    have zero7 : hist D S 7 = 0 := by omega
    rcases hc with huS | huS
    · have e : U ∩ S = U := inter_eq_left.mpr huS
      have hh : U ∈ D.filter (fun B => (B ∩ S).card = 7) :=
        mem_filter.mpr ⟨hu, by rw [e]; exact hd.1 U hu⟩
      exact (Nat.ne_of_gt (card_pos.mpr ⟨U,hh⟩)) zero7
    · have e : U ∩ S = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro x hx
        obtain ⟨hxU,hxS⟩ := mem_inter.mp hx
        exact (mem_compl.mp (huS hxU)) hxS
      have hh : U ∈ D.filter (fun B => (B ∩ S).card = 0) :=
        mem_filter.mpr ⟨hu, by simp [e]⟩
      exact (Nat.ne_of_gt (card_pos.mpr ⟨U,hh⟩)) zero0
end Design16.GoodCuts
