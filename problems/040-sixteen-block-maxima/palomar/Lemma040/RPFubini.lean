module

public import Lemma040.RPDefs

@[expose] public section

namespace Heavy16.Price
open Finset
set_option autoImplicit false

theorem fubini (A : Family) (v : Weight) (p : Rates)
    (sub : ∀ S ∈ A, S ⊆ range 16) :
    charge A v p = ∑ i ∈ range 16, (∑ S ∈ A, if i ∈ S then v S else 0) * (p i : ℝ) := by
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm, charge]
  refine Finset.sum_congr rfl fun S hS => ?_
  rw [cost, Nat.cast_sum, Finset.mul_sum]
  calc
    _ = ∑ i ∈ S, (if i ∈ S then v S else 0) * (p i : ℝ) := by
      refine Finset.sum_congr rfl fun i hi => ?_
      simp [hi]
    _ = _ := by
      refine Finset.sum_subset (sub S hS) fun i _ hi => ?_
      simp [hi]

theorem upper {A : Family} {v : Weight} (h : Physical A v) (p : Rates) :
    charge A v p ≤ 36 * (spend p : ℝ) := by
  rw [fubini A v p h.sub, spend, Nat.cast_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun i hi => ?_
  exact mul_le_mul_of_nonneg_right (h.cap i hi) (Nat.cast_nonneg _)

end Heavy16.Price
