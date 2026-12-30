import LineProof

/-!
A rank bound is needed only on the intersections with the target.
The fractional vector is any feasible vector on the available indices.
-/
namespace CriticalJoin.Uniform
open Finset Greedy
set_option autoImplicit false
universe u v
variable {α : Type u} {ι : Type v} [DecidableEq α]
  {I : Finset ι} {F : ι → Finset α} {W : Finset α} {x : ι → ℝ}

/-- Counting fractional incidences, including coincident columns separately. -/
theorem count_mass {r : ℕ}
    (nn : ∀ i ∈ I, 0 ≤ x i)
    (load : ∀ p ∈ W, 1 ≤ ∑ i ∈ I, if p ∈ F i then x i else 0)
    (small : ∀ i ∈ I, (F i ∩ W).card ≤ r) :
    (W.card : ℝ) ≤ (r : ℝ) * ∑ i ∈ I, x i := by
  calc
    _ = ∑ _p ∈ W, (1 : ℝ) := by simp
    _ ≤ ∑ p ∈ W, ∑ i ∈ I, if p ∈ F i then x i else 0 := sum_le_sum load
    _ = ∑ i ∈ I, ((F i ∩ W).card : ℝ) * x i := by
      simpa only [sum_filter] using incidence_count I F W x
    _ ≤ ∑ i ∈ I, (r : ℝ) * x i :=
      sum_le_sum fun i hi => mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (small i hi)) (nn i hi)
    _ = _ := (mul_sum ..).symm

/-- A minimum by original IDs. Zero-weight IDs remain available. -/
theorem minimum_four
    (nn : ∀ i ∈ I, 0 ≤ x i)
    (load : ∀ p ∈ W, 1 ≤ ∑ i ∈ I, if p ∈ F i then x i else 0)
    (small : ∀ i ∈ I, (F i ∩ W).card ≤ 4) :
    ∃ J ⊆ I, (∀ p ∈ W, ∃ i ∈ J, p ∈ F i) ∧
      (∀ K ⊆ I, (∀ p ∈ W, ∃ i ∈ K, p ∈ F i) → J.card ≤ K.card) ∧
      7 * (J.card : ℝ) ≤ 12 * ∑ i ∈ I, x i := by
  obtain ⟨J, sub, hit, _, opt, bound⟩ := original21 nn load
  refine ⟨J, sub, hit, opt, ?_⟩
  have bill := count_mass nn load small
  norm_num only [Nat.cast_ofNat] at bill
  linarith only [bound, bill]

theorem cover_four
    (nn : ∀ i ∈ I, 0 ≤ x i)
    (load : ∀ p ∈ W, 1 ≤ ∑ i ∈ I, if p ∈ F i then x i else 0)
    (small : ∀ i ∈ I, (F i ∩ W).card ≤ 4) :
    7 * ((I.image F).coveringNum W : ℝ) ≤ 12 * ∑ i ∈ I, x i := by
  obtain ⟨J, sub, hit, _, bill⟩ := minimum_four nn load small
  exact le_trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (id_bound sub hit))
    (by norm_num : (0 : ℝ) ≤ 7)) bill

theorem cover_rank {r : ℕ} (hr : 4 ≤ r)
    (nn : ∀ i ∈ I, 0 ≤ x i)
    (load : ∀ p ∈ W, 1 ≤ ∑ i ∈ I, if p ∈ F i then x i else 0)
    (small : ∀ i ∈ I, (F i ∩ W).card ≤ r) :
    ((I.image F).coveringNum W : ℝ) ≤ Lines.f r * ∑ i ∈ I, x i := by
  refine (Lines.rank_line hr nn load).trans ?_
  have b := mul_le_mul_of_nonneg_left (count_mass nn load small) (Lines.b_pos hr).le
  calc
    _ ≤ Lines.a r * (∑ i ∈ I, x i) + Lines.b r * (r * ∑ i ∈ I, x i) :=
      add_le_add le_rfl b
    _ = _ := by unfold Lines.f; ring

end CriticalJoin.Uniform
