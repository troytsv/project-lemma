import Credit
import Mathlib.Algebra.BigOperators.Field

open Finset LatinPhase
noncomputable section
namespace LatinCalibration.Checks

private theorem gap_to_last (k : ℕ) :
    (∑ i ∈ range k, |(k : ℝ) - i|) = (k : ℝ) * ((k : ℝ) + 1) / 2 := by
  have e : (∑ i ∈ range k, |(k : ℝ) - i|) =
      ∑ i ∈ range k, ((k : ℝ) + 1/2 - ((i : ℝ) + 1/2)) := by
    apply sum_congr rfl
    intro i hi
    have h : (i : ℝ) ≤ k := by exact_mod_cast (mem_range.mp hi).le
    rw [abs_of_nonneg (sub_nonneg.mpr h)]
    ring
  rw [e, sum_sub_distrib, range_center, sum_const, card_range, nsmul_eq_mul]
  ring

private theorem ordered_gaps (k : ℕ) :
    (∑ i ∈ range k, ∑ j ∈ range k, |(i : ℝ) - j|) =
      (k : ℝ) * ((k : ℝ) - 1) * ((k : ℝ) + 1) / 3 := by
  induction k with
  | zero => simp
  | succ k ih =>
    have last (i : ℕ) : (∑ j ∈ range (k+1), |(i : ℝ) - j|) =
        (∑ j ∈ range k, |(i : ℝ) - j|) + |(k : ℝ) - i| := by
      rw [sum_range_succ, abs_sub_comm (i : ℝ) (k : ℝ)]
    rw [sum_range_succ]
    simp only [last, sum_add_distrib, ih, gap_to_last, sub_self, abs_zero, Nat.cast_succ]
    ring

/-- Two different labels drawn from the same tie block occupy distinct
    positions. The diagonal contributes zero to the numerator. -/
def tiePairDistance (k n : ℕ) (r : ℝ) : ℝ :=
  (∑ i ∈ range k, ∑ j ∈ range k,
    |(r + i + 1/2) / n - (r + j + 1/2) / n|) / ((k : ℝ) * ((k : ℝ) - 1))

theorem tie_pair_exact (k n : ℕ) (r : ℝ) (hk : 2 ≤ k) (hn : k ≤ n) :
    tiePairDistance k n r = ((k : ℝ) + 1) / (3 * (n : ℝ)) := by
  have hk₁ : (1 : ℝ) < k := by exact_mod_cast (show 1 < k from hk)
  have hk₀ : (0 : ℝ) < k := lt_trans zero_lt_one hk₁
  have hkm : 0 < (k : ℝ) - 1 := sub_pos.mpr hk₁
  have hn₀ : (0 : ℝ) < n := lt_of_lt_of_le hk₀ (by exact_mod_cast hn)
  have edge (i j : ℕ) : |(r + i + 1/2) / n - (r + j + 1/2) / n| =
      |(i : ℝ) - j| / n := by
    rw [← sub_div, abs_div, abs_of_pos hn₀,
      show r + i + 1/2 - (r + j + 1/2) = (i : ℝ) - j by ring]
  simp only [tiePairDistance, edge, ← sum_div, ordered_gaps]
  field_simp

theorem tie_three_ten (r : ℝ) : tiePairDistance 3 10 r = 2/15 := by
  rw [tie_pair_exact 3 10 r (by decide) (by decide)]
  norm_num

theorem tie_two_ten (r : ℝ) : tiePairDistance 2 10 r = 1/10 := by
  rw [tie_pair_exact 2 10 r (by decide) (by decide)]
  norm_num

end LatinCalibration.Checks
end
