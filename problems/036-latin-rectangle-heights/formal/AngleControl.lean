import FloorEdge

/-! A finite counterexample to ignoring the rounding margin when
applying (1a), not to a lower bound on the actual ceiling score. -/

open Real LatinRectangle
noncomputable section
namespace LatinFloor

theorem pi_control : (25:ℝ)/8 < π ∧ π < (63:ℝ)/20 := by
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

theorem cutoff_control : (3:ℝ)/5 < 6/π^2 ∧ 6/π^2 < (59:ℝ)/96 := by
  obtain ⟨hl,hu⟩ := pi_control
  have hp : 0 < π^2 := by positivity
  rw [lt_div_iff₀ hp,div_lt_iff₀ hp]
  constructor <;> nlinarith [pi_pos]

/-- At 3/5 of 24, the two roundings land on opposite sides of the cutoff.
The finite lower expression changes sign. -/
theorem rounding_control :
    ⌊(3:ℝ)/5*24⌋₊ = 14 ∧ ⌈(3:ℝ)/5*24⌉₊ = 15 ∧
    ⌊6/π^2*24⌋₊ = 14 ∧ 6/π^2*24 < 15 ∧
    0 < (24:ℝ)^3/12 * (6/π^2 - 14/24) + 24*(14-3)/24 ∧
    (24:ℝ)^3/12 * (6/π^2 - 15/24) + 24*(15-3)/24 < 0 := by
  obtain ⟨h₁,h₂⟩ := cutoff_control
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · rw [Nat.floor_eq_iff (by norm_num : (0:ℝ) ≤ 3/5*24)]
    norm_num
  · rw [Nat.ceil_eq_iff (by decide : 15 ≠ 0)]
    norm_num
  · rw [Nat.floor_eq_iff (by positivity : (0:ℝ) ≤ 6/π^2*24)]
    norm_num
    constructor <;> linarith only [h₁,h₂]
  · linarith only [h₂]
  · linarith only [h₁]
  · linarith only [h₂]

/-- The older finite price alone is negative here. Both heights are real
Latin objects. The sharper bound holds for every 14-row object. -/
theorem width_twenty_four :
    (24:ℤ)^3 - 24 - 2*14*24*25 < 0 ∧
    (∀ R : Rectangle 14 24, (6:ℝ) ≤ (imbalance R:ℝ)) ∧
    Nonempty (Rectangle 14 24) ∧ Nonempty (Rectangle 15 24) := by
  obtain ⟨S,_⟩ := LatinGrid.broad_centers 14 24 4 (by decide) (by decide) (by decide)
  obtain ⟨T,_⟩ := LatinGrid.broad_centers 15 24 4 (by decide) (by decide) (by decide)
  refine ⟨by decide, fun R => ?_, ⟨S⟩, ⟨T⟩⟩
  have h := endpoint_bound (by decide : 0 < 14) (by decide : 24 ≤ 24)
    (by push_cast; linarith only [cutoff_control.1]) R
  norm_num at h
  exact h

end LatinFloor
end
