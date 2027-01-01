import TMDefs

namespace CriticalJoin.Terminal
open Finset RealPrice Restrict Greedy
set_option autoImplicit false
universe u v
variable {α : Type u} {ι : Type v} [DecidableEq α]
variable {I : Finset ι} {F : ι → Finset α} {W U V : Finset α} {x : ι → ℝ}

theorem covered_of_trace (h : Traces I F W x U) : Covered I F U := by
  obtain ⟨_, sub, _, _, cv, _⟩ := h
  intro a ha
  obtain ⟨i, hi, hit⟩ := cv a ha
  exact ⟨i, sub hi, hit⟩

/-- A minimum cover can keep its original representatives among the live IDs. -/
theorem live_rank (cv : Covered I F U) :
    rank (active I F U) F U = rank I F U := by
  apply le_antisymm
  · obtain ⟨J, sub, ct, hit⟩ := choose_ids (I := I) (F := F) (V := U) cv
    exact le_trans (id_bound sub hit) ct.le
  · have live : Covered (active I F U) F U := by
      intro a ha
      obtain ⟨i, hi, hit⟩ := cv a ha
      exact ⟨i, mem_active.mpr ⟨hi, a, ha, hit⟩, hit⟩
    obtain ⟨J, sub, ct, hit⟩ := choose_ids (I := active I F U) (F := F) (V := U) live
    have ji : J ⊆ I := by
      intro j hj
      exact (mem_active.mp (mem_active.mp (sub hj)).1).1
    exact le_trans (id_bound ji hit) ct.le

/-- On restriction each remaining label keeps all its incident IDs and loads.
The original sizes are still measured on W. -/
theorem restrict_trace (h : Traces I F W x U) (sub : V ⊆ U) :
    Traces I F W x V := by
  obtain ⟨uw, inside, old, full, cv, bounds⟩ := h
  have same (a : α) (ha : a ∈ V) :
      (active I F V).filter (fun i => a ∈ F i) = I.filter (fun i => a ∈ F i) := loads ha
  refine ⟨Subset.trans sub uw, filter_subset _ _, same, ?_, ?_, ?_⟩
  · intro a ha
    rw [← sum_filter, same a ha, ← old a (sub ha), sum_filter]
    exact full a (sub ha)
  · intro a ha
    obtain ⟨i, hi, hit⟩ := cv a (sub ha)
    exact ⟨i, mem_active.mpr ⟨inside hi, a, ha, hit⟩, hit⟩
  · intro i hi
    obtain ⟨valid, _, size, small⟩ := bounds i (active_mono sub hi)
    have le : (F i ∩ V).card ≤ (F i ∩ U).card := card_le_card (inter_subset_inter_left sub)
    exact ⟨valid, card_pos.mpr (mem_filter.mp hi).2, le.trans size, le.trans small⟩

end CriticalJoin.Terminal
