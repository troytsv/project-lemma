module

public import Lemma039.LatinBTSpectrum

@[expose] public section

open Finset LatinDisc
noncomputable section
namespace LatinBetween

variable {p : ℕ} [Fact p.Prime]

private theorem window_contract (k : ℕ) (hk : 0 < k) (i : ZMod p) (x : ℂ) :
    ‖x * window p k i‖ ≤ ‖x‖ := by
  rw [norm_mul]
  apply mul_le_of_le_one_right (norm_nonneg _)
  rw [window, norm_div, Complex.norm_natCast, div_le_iff₀ (by exact_mod_cast hk), one_mul]
  exact (norm_sum_le _ _).trans (by simp)

theorem spec_budget (f : ZMod p → ℂ) (hf : ∀ s, ‖f s‖ ≤ 1) (k : ℕ) (hk : 0 < k) :
    fullNorm (spec f k) ≤ 1 := by
  refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
  refine le_trans ?_ (square_budget f hf)
  exact sum_le_sum (fun i _ =>
    pow_le_pow_left₀ (norm_nonneg _) (window_contract k hk i (hat f i)) 2)

theorem spec_diff (f : ZMod p → ℂ) (hf : ∀ s, ‖f s‖ ≤ 1)
    (ht : LatinDisc.tv f ≤ 4) (k : ℕ) (hk : 0 < k) :
    fullNorm (fun i => spec f k i - spec f (k+k) i) ≤ 2 * Real.sqrt ((k:ℝ)/p) := by
  refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
  rw [mul_pow, Real.sq_sqrt (by positivity)]
  calc
    _ ≤ (∑ i, ‖hat (shiftDiff f k) i‖^2) / 2^2 := by
      rw [sum_div]
      apply sum_le_sum
      intro i _
      have e : spec f k i - spec f (k+k) i = hat (shiftDiff f k) i * window p k i / 2 := by
        rw [spec, spec, diff_hat, window_step k hk]
        ring
      change ‖spec f k i - spec f (k+k) i‖ ^ 2 ≤ _
      rw [e, norm_div, Complex.norm_ofNat, div_pow]
      exact div_le_div_of_nonneg_right
        (pow_le_pow_left₀ (norm_nonneg _) (window_contract k hk i _) 2) (by positivity)
    _ ≤ (2 * 1 * ((k:ℝ) * 4) / (p:ℝ)) / 2^2 :=
      div_le_div_of_nonneg_right (diff_sq f hf ht k) (by positivity)
    _ = 2 * ((k:ℝ)/p) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (by norm_num) (by positivity)

theorem last_smooth (f : ZMod p → ℂ) (hf : ∀ s, ‖f s‖ ≤ 1)
    (k : ℕ) (hk : 0 < k) (h : k ≤ p) (hl : p < k+k) : LatinDisc.smooth f k ≤ 2 := by
  have ht : (p:ℝ)/k ≤ 2 := by
    rw [div_le_iff₀ (by exact_mod_cast hk), two_mul]
    exact_mod_cast hl.le
  apply le_of_sq_le_sq _ (by positivity)
  refine (window_cs f k hk h).trans ?_
  exact (mul_le_mul (square_budget f hf) ht (by positivity) (by positivity)).trans (by norm_num)

end LatinBetween
end
