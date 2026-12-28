module

public import Lemma039.LatinBTSpectrum

@[expose] public section

open Finset LatinPhase
noncomputable section
namespace LatinBetween

variable {p : ℕ} [Fact p.Prime]

private theorem star_squares_nonneg (A : ZMod p → ℂ) :
    0 ≤ ∑ q ∈ LatinPhase.star p, ‖A q‖^2 :=
  sum_nonneg fun _ _ => sq_nonneg _

theorem rms_add (A D : ZMod p → ℂ) :
    rms (fun q => A q + D q) ≤ rms A + rms D := by
  unfold rms
  refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
  have cs := Real.sum_mul_le_sqrt_mul_sqrt (LatinPhase.star p)
    (fun q => ‖A q‖) (fun q => ‖D q‖)
  calc
    _ ≤ ∑ q ∈ LatinPhase.star p, (‖A q‖^2 + ‖D q‖^2 + 2 * (‖A q‖ * ‖D q‖)) := by
      apply sum_le_sum
      intro q _
      exact (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le (A q) (D q)) 2).trans_eq
        (by ring)
    _ ≤ _ := by
      rw [sum_add_distrib, sum_add_distrib, ← mul_sum, add_sq,
        Real.sq_sqrt (star_squares_nonneg A), Real.sq_sqrt (star_squares_nonneg D)]
      linarith only [cs]

private theorem rms_sum (s : Finset (ZMod p)) (f : ZMod p → ZMod p → ℂ) :
    rms (fun q => ∑ h ∈ s, f h q) ≤ ∑ h ∈ s, rms (f h) := by
  induction s using Finset.induction_on with
  | empty => simp [rms]
  | @insert a s ha ih =>
    simp only [sum_insert ha]
    exact (rms_add (f a) (fun q => ∑ h ∈ s, f h q)).trans (add_le_add le_rfl ih)

theorem cross_left (A D : ZMod p → ℂ) :
    rms (cross A D) ≤ fullNorm A * (∑ h, ‖D h‖) := by
  refine (rms_sum (LatinPhase.star p) (fun h q => A (-q * h) * D h)).trans ?_
  calc
    _ ≤ ∑ h ∈ LatinPhase.star p, fullNorm A * ‖D h‖ := by
      apply sum_le_sum
      intro h hh
      have e : (∑ q ∈ LatinPhase.star p, ‖A (-q * h)‖^2) =
          ∑ q ∈ LatinPhase.star p, ‖A q‖^2 := by
        simpa only [neg_mul, mul_neg] using
          sum_star_mul (neg_ne_zero.mpr (LatinPhase.mem_star.mp hh)) (fun q => ‖A q‖^2)
      simp only [rms, norm_mul, mul_pow, ← sum_mul]
      rw [e, Real.sqrt_mul (star_squares_nonneg A),
        Real.sqrt_sq (norm_nonneg _)]
      apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
      unfold fullNorm
      apply Real.sqrt_le_sqrt
      rw [sum_star]
      exact sub_le_self _ (sq_nonneg _)
    _ ≤ _ := by
      rw [← mul_sum, sum_star]
      exact mul_le_mul_of_nonneg_left (sub_le_self _ (norm_nonneg _)) (Real.sqrt_nonneg _)

theorem cross_swap (A D : ZMod p → ℂ) {q : ZMod p} (hq : q ≠ 0) :
    cross A D q = cross D A q⁻¹ := by
  rw [cross, cross, ← sum_star_mul (neg_ne_zero.mpr hq) (fun h => D (-q⁻¹ * h) * A h)]
  apply sum_congr rfl
  intro h _
  rw [mul_comm h (-q), ← mul_assoc, neg_mul_neg, inv_mul_cancel₀ hq, one_mul, mul_comm]

theorem cross_right (A D : ZMod p → ℂ) :
    rms (cross A D) ≤ (∑ h, ‖A h‖) * fullNorm D := by
  rw [mul_comm]
  refine le_trans (le_of_eq ?_) (cross_left D A)
  unfold rms
  apply congrArg Real.sqrt
  refine sum_bij' (fun q _ => q⁻¹) (fun q _ => q⁻¹) ?_ ?_
    (fun q _ => inv_inv q) (fun q _ => inv_inv q) ?_
  · exact fun _ h => LatinPhase.mem_star.mpr (inv_ne_zero (LatinPhase.mem_star.mp h))
  · exact fun _ h => LatinPhase.mem_star.mpr (inv_ne_zero (LatinPhase.mem_star.mp h))
  · intro q h
    rw [cross_swap A D (LatinPhase.mem_star.mp h)]

end LatinBetween
end
