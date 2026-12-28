module

public import Lemma039.SelectionSpec
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

@[expose] public section

open Real LatinPhase
noncomputable section
namespace LatinSelect

/- The sine comparison is from lower/AngleControl.lean, LatinFloor.pi_control.
   Retain the focused import rather than depend on the entire lower proof. -/
private theorem six_pi_window : (25:ℝ)/8 < π ∧ π < (63:ℝ)/20 := by
  have h₁ := (abs_le.mp (sin_bound (by norm_num : |(25:ℝ)/48| ≤ 1))).2
  have h₂ := (abs_le.mp (sin_bound (by norm_num : |(21:ℝ)/40| ≤ 1))).1
  norm_num at h₁ h₂
  constructor
  · by_contra! h
    have hs := sin_le_sin_of_le_of_le_pi_div_two
      (show -(π/2) ≤ π/6 by linarith [pi_pos])
      (show (25:ℝ)/48 ≤ π/2 by linarith [two_le_pi]) (by linarith only [h])
    rw [sin_pi_div_six] at hs
    linarith only [hs,h₁]
  · by_contra! h
    have hs := sin_le_sin_of_le_of_le_pi_div_two
      (show -(π/2) ≤ (21:ℝ)/40 by linarith [pi_pos])
      (show π/6 ≤ π/2 by linarith [pi_pos]) (by linarith only [h])
    rw [sin_pi_div_six] at hs
    linarith only [hs,h₂]

theorem six_window : (24:ℝ)/40 < 6/π^2 ∧ 6/π^2 < (24:ℝ)/39 := by
  obtain ⟨hl,hu⟩ := six_pi_window
  have hp : 0 < π^2 := by positivity
  rw [lt_div_iff₀ hp,div_lt_iff₀ hp]
  constructor <;> nlinarith [pi_pos]

theorem cutoff_between : (1:ℝ)/2 < 6/π^2 ∧ 6/π^2 < (2:ℝ)/3 := by
  obtain ⟨hl,hu⟩ := six_window
  constructor <;> linarith only [hl,hu]

end LatinSelect
end
