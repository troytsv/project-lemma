module

public import Lemma039.LatinBTField
public import Lemma039.LatinBTWeight

@[expose] public section

open Finset LatinPhase
noncomputable section
namespace LatinBetween

variable {m p : ℕ} [NeZero m] [Fact p.Prime]

private theorem grid_mean_sq (f : H m → ℝ) :
    ((∑ v, f v) / (m:ℝ)^2)^2 ≤ (∑ v, (f v)^2) / (m:ℝ)^2 := by
  have hm : 0 < (m:ℝ) := by exact_mod_cast NeZero.pos m
  have h := sum_mul_sq_le_sq_mul_sq univ (fun _ : H m => (1:ℝ)) f
  simp only [one_mul, one_pow, sum_const, nsmul_eq_mul, mul_one, card_univ, card_H,
    Nat.cast_pow] at h
  rw [div_pow, sq ((m:ℝ)^2), ← div_div]
  exact div_le_div_of_nonneg_right
    ((div_le_iff₀ (by positivity)).mpr (h.trans_eq (mul_comm _ _))) (by positivity)

theorem slope_sum (hp : m < p) (b c : H m) {j : ZMod p} (hj : j ≠ 0) :
    (∑ l ∈ LatinPhase.star p, (corr b c j l)^2) ≤
        227^2 * (1/(ord (det b c) : ℝ)^4) := by
  let a := (ord (det b c):ℝ)
  let f (v : H m) (q : ZMod p) := fieldCorr (a * theta b v) (a * theta c v) q
  have h (v : H m) : (∑ l ∈ LatinPhase.star p, (f v (l/j))^2) ≤ (227:ℝ)^2 := by
    simp only [div_eq_mul_inv]
    rw [sum_star_mul (inv_ne_zero hj) (fun q => (f v q)^2)]
    exact field_bound p _ _
  have hm : 0 < (m:ℝ) := by exact_mod_cast NeZero.pos m
  have hjensen : (∑ l ∈ LatinPhase.star p, ((∑ v, f v (l/j))/(m:ℝ)^2)^2) ≤ (227:ℝ)^2 := by
    refine (sum_le_sum (fun l _ => grid_mean_sq (fun v => f v (l/j)))).trans ?_
    rw [← sum_div, sum_comm]
    refine (div_le_iff₀ (by positivity)).mpr ((sum_le_sum fun v _ => h v).trans ?_)
    rw [sum_const, nsmul_eq_mul, card_univ, card_H, Nat.cast_pow, mul_comm]
  simp only [collapse hp b c hj]
  change (∑ l ∈ LatinPhase.star p, (((∑ v, f v (l/j))/(m:ℝ)^2)/a^2)^2) ≤ 227^2*(1/a^4)
  simp only [div_pow _ (a^2), ← pow_mul, ← sum_div, mul_one_div]
  exact div_le_div_of_nonneg_right hjensen (by positivity)

def gridRows (m p : ℕ) [NeZero m] [NeZero p] := L m ×ˢ LatinPhase.star p

theorem row_sum (hp : m < p) {b : H m} (hb : b ∈ L m) {j : ZMod p} (hj : j ≠ 0) :
    (∑ s ∈ gridRows m p, (corr b s.1 j s.2)^2) ≤ 227^2 * (2*(m:ℝ)) := by
  rw [gridRows, sum_product]
  refine (sum_le_sum fun c _ => slope_sum hp b c hj).trans ?_
  rw [← mul_sum]
  exact mul_le_mul_of_nonneg_left (det_weight hb) (by norm_num)

end LatinBetween
end
