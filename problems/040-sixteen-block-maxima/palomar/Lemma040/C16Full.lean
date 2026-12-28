module

public import Lemma040.C16Board
public import Mathlib.Data.Fintype.Card

@[expose] public section

namespace Capacity16
set_option autoImplicit false

/-- Enlarge the indexed blocks and discard duplicates. In the other direction,
    list the distinct blocks and leave any unused slots empty. -/
theorem full_iff (k v : Nat) (k3 : 3 ≤ k) (kv : k ≤ v) :
    (∃ B : Board v, Cover k B) ↔
    ∃ D : Finset (Finset (Fin v)), D.card ≤ 16 ∧ (∀ S ∈ D, S.card = k) ∧
      ∀ x y : Fin v, x ≠ y → ∃ S ∈ D, x ∈ S ∧ y ∈ S := by
  constructor
  · rintro ⟨B, small, meet⟩
    have room : k ≤ Fintype.card (Fin v) := by
      rw [Fintype.card_fin]
      exact kv
    have enlarge := fun i => Finset.exists_superset_card_eq (small i) room
    let T : Board v := fun i => Classical.choose (enlarge i)
    have hT : ∀ i, B i ⊆ T i ∧ (T i).card = k :=
      fun i => Classical.choose_spec (enlarge i)
    refine ⟨Finset.univ.image T, Finset.card_image_le.trans (Finset.card_fin 16).le, ?_, ?_⟩
    · intro S hS
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hS
      exact (hT i).2
    · intro x y hxy
      obtain ⟨i, hx, hy⟩ := meet x y hxy
      exact ⟨T i, Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩,
        (hT i).1 hx, (hT i).1 hy⟩
  · rintro ⟨D, count, full, meet⟩
    let B : Board v := fun j =>
      if h : j.val < D.toList.length then D.toList.get ⟨j.val, h⟩ else ∅
    refine ⟨B, ?_, ?_⟩
    · intro j
      dsimp only [B]
      split
      · rename_i h
        exact (full _ (Finset.mem_toList.mp (List.get_mem D.toList ⟨j.val, h⟩))).le
      · rw [Finset.card_empty]
        exact (Nat.zero_le 3).trans k3
    · intro x y hxy
      obtain ⟨S, hS, hx, hy⟩ := meet x y hxy
      obtain ⟨i, rfl⟩ := List.mem_iff_get.mp (Finset.mem_toList.mpr hS)
      have len : D.toList.length ≤ 16 := D.length_toList.le.trans count
      refine ⟨⟨i.val, Nat.lt_of_lt_of_le i.isLt len⟩, ?_⟩
      dsimp only [B]
      rw [dite_eq_left i.isLt]
      exact ⟨hx, hy⟩

end Capacity16
