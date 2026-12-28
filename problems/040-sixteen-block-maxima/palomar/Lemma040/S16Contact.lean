module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Range

@[expose] public section

set_option autoImplicit false

namespace Sparse16
open Finset

/-- Move to the first new zero, allowing several coordinates to reach it together. -/
theorem contact {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {α : Type} [DecidableEq α] (X : Finset α) (u d : α → K)
    (hu : ∀ x ∈ X, 0 ≤ u x) (hz : ∀ x ∈ X, u x = 0 → d x = 0)
    (hd : ∃ x ∈ X, d x < 0) :
    ∃ t : K, 0 < t ∧ (∀ x ∈ X, 0 ≤ u x + t * d x) ∧
      (∃ x ∈ X, 0 < u x ∧ u x + t * d x = 0) := by
  let N := X.filter fun x => d x < 0
  have hn : N.Nonempty := by
    obtain ⟨x, hx, hdx⟩ := hd
    exact ⟨x, mem_filter.mpr ⟨hx, hdx⟩⟩
  obtain ⟨y, hy, hmin⟩ := N.exists_min_image (fun x => u x / (-d x)) hn
  obtain ⟨hyX, hdy⟩ := mem_filter.mp hy
  have huy : 0 < u y :=
    lt_of_le_of_ne (hu y hyX) fun h => (ne_of_lt hdy) (hz y hyX h.symm)
  let t := u y / (-d y)
  have ht : 0 < t := div_pos huy (neg_pos.mpr hdy)
  have move_eq (x : α) : u x + t * d x = u x - t * (-d x) := by
    rw [mul_neg, sub_neg_eq_add]
  refine ⟨t, ht, ?_, y, hyX, huy, ?_⟩
  · intro x hx
    by_cases hdx : d x < 0
    · rw [move_eq, sub_nonneg]
      exact (le_div_iff₀ (neg_pos.mpr hdx)).mp (hmin x (mem_filter.mpr ⟨hx, hdx⟩))
    · exact add_nonneg (hu x hx) (mul_nonneg ht.le (le_of_not_gt hdx))
  · have h : t * (-d y) = u y := div_mul_cancel₀ _ (ne_of_gt (neg_pos.mpr hdy))
    rw [move_eq, h, sub_self]

end Sparse16
