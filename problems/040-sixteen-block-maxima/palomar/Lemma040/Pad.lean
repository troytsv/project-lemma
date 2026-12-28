module

public import Lemma040.Setup

@[expose] public section

namespace Heavy.Global
open Finset
set_option autoImplicit false

/-- Retain every marked row and saturate the available ten slots at the
ambient limit, even if none of the added four-sets has positive weight. -/
theorem saturate {A P : Family} (sub : P ⊆ A) (cap : (fours P).card ≤ 10) :
    ∃ T : Family, P ⊆ T ∧ T ⊆ A ∧ (∀ S ∈ T, S ∉ P → S.card = 4) ∧
      (fours T).card = min 10 (fours A).card := by
  have inc : fours P ⊆ fours A := by
    intro S h
    obtain ⟨hp, size⟩ := in_fours.mp h
    exact in_fours.mpr ⟨sub hp, size⟩
  have room : (fours P).card ≤ min 10 (fours A).card :=
    le_min cap (card_le_card inc)
  obtain ⟨U, lo, hi, count⟩ :=
    exists_subsuperset_card_eq inc room (min_le_right _ _)
  have rows : fours (P ∪ U) = U := by
    apply Finset.ext
    intro S
    rw [in_fours, mem_union]
    constructor
    · rintro ⟨hp | hu, size⟩
      · exact lo (in_fours.mpr ⟨hp, size⟩)
      · exact hu
    · intro hu
      exact ⟨Or.inr hu, (in_fours.mp (hi hu)).2⟩
  refine ⟨P ∪ U, ?_, ?_, ?_, ?_⟩
  · intro S h
    exact mem_union.mpr (Or.inl h)
  · intro S h
    exact (mem_union.mp h).elim (fun hp => sub hp) (fun hu => (in_fours.mp (hi hu)).1)
  · intro S h hn
    exact (in_fours.mp (hi ((mem_union.mp h).resolve_left hn))).2
  · rw [rows, count]

/-- Only the weaker eight-or-exhaustion test is used in the induction. -/
theorem pad {A P : Family} (sub : P ⊆ A) (cap : (fours P).card ≤ 10) :
    ∃ T : Family, P ⊆ T ∧ T ⊆ A ∧ (∀ S ∈ T, S ∉ P → S.card = 4) ∧
      (fours T).card ≤ 10 ∧ ((fours T = fours A) ∨ 8 ≤ (fours T).card) := by
  obtain ⟨T,lo,hi,added,size⟩ := saturate sub cap
  refine ⟨T,lo,hi,added,?_,?_⟩
  · rw [size]
    exact min_le_left _ _
  by_cases full : (fours A).card ≤ 10
  · left
    apply eq_of_subset_of_card_le _ (size.trans (min_eq_right full)).ge
    intro S h
    exact in_fours.mpr ⟨hi (in_fours.mp h).1,(in_fours.mp h).2⟩
  · right
    rw [size,min_eq_left (by omega)]
    decide

end Heavy.Global
