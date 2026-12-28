module

public import Lemma039.LatinDiscInvert

@[expose] public section

open Finset
noncomputable section
namespace LatinDisc
variable {p : ℕ} [Fact p.Prime]

theorem of_first (r : ZMod p) (a : ZMod p → ℂ) :
    err r (fun s _ => a s) = 0 := by
  simp only [err, sum_const, card_univ, ZMod.card, nsmul_eq_mul, ← mul_sum,
    mul_div_cancel_left₀ _ (p_ne p), sub_self]

theorem first_mode (r i j : ZMod p) (z : ZMod p → ℂ) :
    err r (fun s t => z s * mode i j s t) =
      if j = 0 then 0 else hat z (-(i+r*j)) := by
  by_cases hj : j = 0
  · simp only [hj, ite_true, mode, zero_mul, add_zero]
    exact of_first r _
  rw [ite_eq_right hj, err, hat]
  have hz (s : ZMod p) : (∑ t, z s * mode i j s t) = 0 := by
    simp only [mode, AddChar.map_add_eq_mul, ← mul_sum]
    simp_rw [mul_comm j, orth, ite_eq_right hj, mul_zero]
  simp only [hz, sum_const_zero, zero_div, sub_zero]
  congr 1
  apply sum_congr rfl
  intro s _
  rw [mode]
  congr 2
  ring

theorem pure_mode (r i j : ZMod p) :
    err r (mode i j) = if j = 0 then 0 else if i+r*j = 0 then 1 else 0 := by
  have h := first_mode r i j (fun _ => 1)
  simp only [one_mul, show (fun s t => mode i j s t) = mode i j from rfl] at h
  rw [h]
  split
  · rfl
  rw [hat]
  simp only [one_mul, neg_mul, neg_neg]
  simp_rw [mul_comm (i+r*j), orth]
  split <;> simp [p_ne p]

theorem first_injective (i j : ZMod p) (hj : j ≠ 0) :
    Function.Injective (fun r : ZMod p => -(i+r*j)) := by
  intro r t h
  exact mul_right_cancel₀ hj (add_left_cancel (neg_injective h))

theorem sample_le {α : Type} [DecidableEq α] [Fintype α] (R : Finset α)
    (f : α → α) (hf : Function.Injective f) (v : α → ℝ) (hv : ∀ x, 0 ≤ v x) :
    (∑ r ∈ R, v (f r)) ≤ ∑ x, v x := by
  rw [← sum_image hf.injOn]
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun x _ _ => hv x)

theorem pure_one (R : Finset (ZMod p)) (i j : ZMod p) :
    (∑ r ∈ R, ‖err r (mode i j)‖) ≤ 1 := by
  by_cases hj : j = 0
  · simp [pure_mode, hj]
  have h := sample_le R _ (first_injective i j hj) (fun x => if x = 0 then 1 else 0)
    (by intro x; split <;> norm_num)
  simp only [neg_eq_zero] at h
  simpa [pure_mode, hj, apply_ite norm] using h

theorem square_budget (z : ZMod p → ℂ) {M : ℝ} (hz : ∀ s, ‖z s‖ ≤ M) :
    (∑ i, ‖hat z i‖^2) ≤ M^2 := by
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  rw [parseval, div_le_iff₀ hp]
  calc
    _ ≤ ∑ _s : ZMod p, M^2 :=
      sum_le_sum (fun s _ => pow_le_pow_left₀ (norm_nonneg _) (hz s) _)
    _ = M^2 * (p:ℝ) := by rw [sum_const, card_univ, ZMod.card, nsmul_eq_mul, mul_comm]

theorem first_one (R : Finset (ZMod p)) (i j : ZMod p)
    (z : ZMod p → ℂ) {M : ℝ} (hz : ∀ s, ‖z s‖ ≤ M) :
    (∑ r ∈ R, ‖err r (fun s t => z s * mode i j s t)‖) ≤ Real.sqrt R.card * M := by
  have hM := (norm_nonneg _).trans (hz 0)
  by_cases hj : j = 0
  · simp only [first_mode, ite_eq_left hj, norm_zero, sum_const_zero]
    positivity
  simp only [first_mode, ite_eq_right hj]
  have h := (sample_le R _ (first_injective i j hj) (fun x => ‖hat z x‖^2)
    (fun _ => sq_nonneg _)).trans (square_budget z hz)
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow, Real.sq_sqrt (by positivity)]
  have cs := sum_mul_sq_le_sq_mul_sq R (fun _ => (1:ℝ)) (fun r => ‖hat z (-(i+r*j))‖)
  simp only [one_mul, one_pow, sum_const, nsmul_eq_mul, mul_one] at cs
  exact cs.trans (mul_le_mul_of_nonneg_left h (by positivity))

theorem err_reverse (r : ZMod p) (hr : r ≠ 0) (g : ZMod p → ZMod p → ℂ) :
    err r g = err r⁻¹ (fun s t => g t s) := by
  have h := Equiv.sum_comp (Equiv.mulLeft₀ r hr) (fun t => g (r⁻¹*t) t)
  change (∑ s, g (r⁻¹*(r*s)) (r*s)) = _ at h
  simp only [inv_mul_cancel_left₀ hr] at h
  rw [err, err, h, sum_comm (f := g)]

theorem second_one (R : Finset (ZMod p)) (hR : ∀ r ∈ R, r ≠ 0) (i j : ZMod p)
    (z : ZMod p → ℂ) {M : ℝ} (hz : ∀ s, ‖z s‖ ≤ M) :
    (∑ r ∈ R, ‖err r (fun s t => z t * mode i j s t)‖) ≤ Real.sqrt R.card * M := by
  have h := first_one (R.image Inv.inv) j i z hz
  rw [card_image_of_injective _ inv_injective, sum_image inv_injective.injOn] at h
  refine le_trans (le_of_eq ?_) h
  apply sum_congr rfl
  intro r hr
  rw [err_reverse _ (hR r hr)]
  simp only [mode, add_comm (i*_)]

end LatinDisc
