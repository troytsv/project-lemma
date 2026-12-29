module

public import Lemma041.FBSpec

@[expose] public section

namespace FreeBalance
open Finset

variable {α ι γ : Type*} [DecidableEq α]

/-- Pad a common witness for the zero side of every small column.
If no side is small, this part of the conclusion is vacuous. -/
theorem reserve {s : Finset α} {A : ι → Finset α} {C : γ → Finset α}
    (h : Covered s A C) (r t : ℕ) (hr : r ≤ s.card) (ht : t ≤ r) :
    ∃ d ⊆ s, d.card = r ∧
      ∀ i X, Side s (A i) X → X.card ≤ t → ∀ j, Meet d (C j) := by
  by_cases sm : ∃ i X, Side s (A i) X ∧ X.card ≤ t
  · obtain ⟨i, X, hx, le⟩ := sm
    obtain ⟨d, sub, within, card⟩ :=
      exists_subsuperset_card_eq (hx.inside (h.inside i)) (le.trans ht) hr
    refine ⟨d, within, card, fun _ _ _ _ j => ?_⟩
    obtain ⟨a, ha, hj⟩ := h.cross i j X hx
    exact ⟨a, sub ha, hj⟩
  · obtain ⟨d, sub, card⟩ := exists_subset_card_eq hr
    exact ⟨d, sub, card, fun i X hx le => (sm ⟨i, X, hx, le⟩).elim⟩

/-- Take the side containing p whenever it fits. -/
theorem orient {s X : Finset α} (sub : X ⊆ s) {p : α} (hp : p ∈ s)
    {q : ℕ} (mid : s.card ≤ 2 * q) :
    ∃ Y, Side s X Y ∧ Y.card ≤ q ∧ (p ∉ Y → Y.card + q < s.card) := by
  have size := card_le_card sub
  have diff := card_sdiff_of_subset sub
  by_cases mem : p ∈ X
  · by_cases le : X.card ≤ q
    · exact ⟨X, Or.inl rfl, le, fun bad => (bad mem).elim⟩
    · exact ⟨s \ X, Or.inr rfl, by omega, fun _ => by omega⟩
  · by_cases le : (s \ X).card ≤ q
    · exact ⟨s \ X, Or.inr rfl, le, fun bad => (bad (mem_sdiff.mpr ⟨hp, mem⟩)).elim⟩
    · exact ⟨X, Or.inl rfl, by omega, fun _ => by omega⟩

/-- Put p and the old ones in the support. Leave the copy of p at zero
if the original row was changed. -/
theorem fill {s d X : Finset α} {p : α} (hd : p ∈ d) {q : ℕ}
    (mid : s.card ≤ 2 * q) (le : X.card ≤ q)
    (miss : p ∉ X → X.card + q < s.card)
    (big : q ≤ X.card + d.card) :
    ∃ T ⊆ d, (insert p X).card + T.card = q ∧ (p ∉ X → p ∉ T) := by
  by_cases mem : p ∈ X
  · obtain ⟨T, sub, eq⟩ := exists_subset_card_eq (show q - X.card ≤ d.card by omega)
    exact ⟨T, sub, by rw [Finset.insert_eq_of_mem mem, eq]; omega, fun h => (h mem).elim⟩
  · have small := miss mem
    have room : q - (X.card + 1) ≤ (d.erase p).card := by rw [card_erase_of_mem hd]; omega
    obtain ⟨T, sub, eq⟩ := exists_subset_card_eq room
    exact ⟨T, sub.trans (erase_subset p d), by rw [card_insert_of_notMem mem, eq]; omega,
      fun _ h => notMem_erase p d (sub h)⟩

end FreeBalance
