module

public import Lemma040.C16Weight
public import Lemma040.HSDefs

@[expose] public section

namespace Capacity16.Weighted
open Finset
set_option autoImplicit false

/-- Unit loads from integer multiplicities. All sums are over the supplied family,
    even when w takes nonzero values elsewhere. -/
theorem unit_data {k N : Nat} {A : Finset (Finset Nat)} {w : Finset Nat → Nat}
    (h : Capacity16.Weighted k N A w) (hk : 0 < k) :
    (∀ S ∈ A, 0 < (w S : ℝ) / k) ∧
    (∀ i ∈ range 16, (∑ S ∈ A, if i ∈ S then (w S : ℝ) / k else 0) ≤ 1) ∧
    (∑ S ∈ A, (w S : ℝ) / k) = (N : ℝ) / k ∧
    (41 ≤ 12 * (∑ S ∈ A, (w S : ℝ) / k) ↔ 41 * k ≤ 12 * N) := by
  have pos : (0 : ℝ) < k := by exact_mod_cast hk
  have scale (u : Finset Nat → Nat) :
      (∑ S ∈ A, (u S : ℝ) / k) = ((∑ S ∈ A, u S : Nat) : ℝ) / k := by
    simp only [Nat.cast_sum, div_eq_mul_inv, Finset.sum_mul]
  have total := scale w
  rw [h.total] at total
  refine ⟨fun S hs => div_pos (by exact_mod_cast h.pos S hs) pos, ?_, total, ?_⟩
  · intro i hi
    have same : (∑ S ∈ A, if i ∈ S then (w S : ℝ) / k else 0) =
        (∑ S ∈ A, ((if i ∈ S then w S else 0 : Nat) : ℝ) / k) := by
      apply sum_congr rfl
      intro S _
      by_cases a : i ∈ S <;> simp [a]
    rw [same,scale,div_le_iff₀ pos,one_mul]
    exact_mod_cast h.cap i hi
  · rw [total,← mul_div_assoc,le_div_iff₀ pos]
    exact_mod_cast (Iff.rfl : 41 * k ≤ 12 * N ↔ 41 * k ≤ 12 * N)

end Capacity16.Weighted
