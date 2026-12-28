module

public import Lemma039.FirstRow
public import Lemma039.RangeThreshold
public import Lemma039.Diagonal

@[expose] public section

open LatinRectangle Filter
noncomputable section
namespace LatinSelect

/-- Equation (1a), obtained from the previously checked finite result. -/
theorem lower_input : Spectral := by
  intro k n hk hkn L
  exact LatinFloor.finite_lower (by omega) (by omega) L

/-- The spectral ingredient is discharged. Only the fixed-class
    estimate (14) remains an input. -/
theorem equation15 (h : Estimate14) {a : ℝ} (ha : 1/2 ≤ a) (ha₀ : a ≤ cutoff) :
    (cutoff-a)/12 ≤ rangeConstant a ∧ rangeConstant a ≤ 5/(3*a)*(cutoff-a) :=
  both15 h lower_input ha ha₀

theorem lower_threshold (h : Estimate14) {a : ℝ} (ha : 0 < a) :
    (∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop, ∀ k : ℕ, 2 ≤ k →
      (k:ℝ) ≤ a*n → ∀ L : Rectangle k n, c * (n:ℝ)^3 ≤ (imbalance L:ℝ)) ↔
    a < cutoff :=
  uniform_iff h lower_input ha

end LatinSelect
end
