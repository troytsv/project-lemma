module

public import Lemma039.CorePhase

@[expose] public section

open Finset
noncomputable section
namespace LatinPhase

theorem beta_neg (t : ℝ) : beta (-t) = beta t := by
  unfold beta
  by_cases h : Int.fract t = 0
  · rw [Int.fract_neg_eq_zero.mpr h, h]
  · rw [Int.fract_neg h]
    ring

theorem folded_neg (t : ℝ) : folded (-t) = folded t := by
  unfold folded
  by_cases h : Int.fract t = 0
  · rw [Int.fract_neg_eq_zero.mpr h, h]
  · rw [Int.fract_neg h, sub_sub_cancel, min_comm]

theorem folded_bounds (t : ℝ) : 0 ≤ folded t ∧ folded t ≤ 1 := by
  have h₀ := Int.fract_nonneg t
  have h₁ := Int.fract_lt_one t
  unfold folded
  rcases le_total (Int.fract t) (1 - Int.fract t) with h | h
  · rw [min_eq_left h]
    constructor <;> linarith
  · rw [min_eq_right h]
    constructor <;> linarith

/- Replacing a phase by its representative in [0,1/2] can interchange
   the two terms, so it is their sum that passes to representatives. -/
private theorem fold_first (t v : ℝ) :
    beta (t - v) + beta (t + v) =
    beta (folded t / 2 - v) + beta (folded t / 2 + v) := by
  let x := Int.fract t
  have hx : x + (⌊t⌋ : ℝ) = t := Int.fract_add_floor t
  have hs : x - v + (⌊t⌋ : ℝ) = t - v := by linarith only [hx]
  have ha : x + v + (⌊t⌋ : ℝ) = t + v := by linarith only [hx]
  have hf : folded t / 2 = min x (1 - x) := by
    change 2 * min x (1 - x) / 2 = min x (1 - x)
    ring
  rw [← hs, ← ha, beta_add_int, beta_add_int, hf]
  rcases le_total x (1 - x) with h | h
  · rw [min_eq_left h]
  · have hm : 1 - x - v = -(x + v) + ((1 : ℤ) : ℝ) := by
      rw [Int.cast_one]
      ring
    have hp : 1 - x + v = -(x - v) + ((1 : ℤ) : ℝ) := by
      rw [Int.cast_one]
      ring
    rw [min_eq_right h, hm, hp, beta_add_int, beta_add_int, beta_neg, beta_neg, add_comm]

private theorem fold_both (t v : ℝ) :
    beta (t - v) + beta (t + v) =
    beta (folded t / 2 - folded v / 2) + beta (folded t / 2 + folded v / 2) := by
  rw [fold_first t v, ← beta_neg (folded t / 2 - v), neg_sub, add_comm (folded t / 2) v,
      fold_first v (folded t / 2), ← beta_neg (folded v / 2 - folded t / 2),
      neg_sub, add_comm (folded v / 2) (folded t / 2)]

private theorem fold_double (t : ℝ) : beta (2 * t) = beta (folded t) := by
  have h := fold_both t t
  rw [sub_self, sub_self, ← two_mul t, show folded t / 2 + folded t / 2 = folded t by ring] at h
  exact add_left_cancel h

theorem ell_folded (t : ℝ) : ell (folded t) = 1/3 + beta (2*t) := by
  obtain ⟨h₀, h₁⟩ := folded_bounds t
  rw [fold_double, beta_unit h₀ h₁]
  unfold ell
  ring

theorem fold_identity (t v : ℝ) :
    |folded t - folded v| =
    1/3 - 2*beta (t-v) - 2*beta (t+v) + beta (2*t) + beta (2*v) := by
  obtain ⟨ht₀, ht₁⟩ := folded_bounds t
  obtain ⟨hv₀, hv₁⟩ := folded_bounds v
  have h := fold_both t v
  rw [beta_unit (x := folded t / 2 + folded v / 2) (by linarith) (by linarith)] at h
  rw [fold_double t, fold_double v, beta_unit ht₀ ht₁, beta_unit hv₀ hv₁]
  rcases le_total (folded v) (folded t) with hle | hle
  · rw [abs_of_nonneg (sub_nonneg.mpr hle)]
    rw [beta_unit (x := folded t / 2 - folded v / 2) (by linarith) (by linarith)] at h
    linarith only [h]
  · rw [abs_of_nonpos (sub_nonpos.mpr hle)]
    rw [← beta_neg (folded t / 2 - folded v / 2), neg_sub,
        beta_unit (x := folded v / 2 - folded t / 2) (by linarith) (by linarith)] at h
    linarith only [h]

end LatinPhase
end
