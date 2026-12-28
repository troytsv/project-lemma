module

public import Lemma039.Wave

@[expose] public section

open Finset Real
noncomputable section
namespace LatinFloor

/- The available cache provides Real.sin_bound in Trigonometric.Basic.
The following Taylor argument also occurs in mathlib's
Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds, Real.sin_lt. -/
theorem sine_strict {x : ℝ} (hx : 0 < x) : sin x < x := by
  rcases lt_or_ge 1 x with h | h
  · exact (sin_le_one x).trans_lt h
  have ha := abs_of_pos hx
  have hz := le_of_abs_le (sin_bound (show |x| ≤ 1 by rwa [ha]))
  rw [ha] at hz
  have h5 : x^5 ≤ x^3 := pow_le_pow_of_le_one hx.le h (by decide)
  linarith only [hz,h5,pow_pos hx 3]

theorem pi_bounds : 3 < π ∧ π ≤ 4 := by
  have h := sine_strict (show 0 < π / 6 by positivity)
  rw [sin_pi_div_six] at h
  exact ⟨by linarith, pi_le_four⟩

theorem cutoff_bounds : (3:ℝ)/8 ≤ 6 / π^2 ∧ 6 / π^2 < (2:ℝ)/3 := by
  have hl := pi_bounds.1
  have hu := pi_bounds.2
  have hp : 0 < π^2 := by positivity
  rw [le_div_iff₀ hp, div_lt_iff₀ hp]
  constructor
  · nlinarith [pi_pos]
  · nlinarith

variable {n : ℕ}

theorem wave_prefix_energy (hn : 2 ≤ n) :
    (2 * sin (pitch n / 2)) ^ 2 *
      (2 * ∑ j ∈ range n, (∑ i ∈ range j, wave n i) ^ 2) = n := by
  rw [mul_left_comm, Finset.mul_sum]
  simp_rw [← mul_pow, wave_prefix, sine_norm hn]
  ring

theorem wave_energy_floor (hn : 2 ≤ n) :
    (n:ℝ)^3 / π^2 ≤ 2 * ∑ j ∈ range n, (∑ i ∈ range j, wave n i) ^ 2 := by
  let E := 2 * ∑ j ∈ range n, (∑ i ∈ range j, wave n i) ^ 2
  have he : 0 ≤ E := by unfold E; positivity
  obtain ⟨hp,_,hs,_⟩ := pitch_angles hn
  have h : 2 * sin (pitch n / 2) ≤ pitch n := by
    linarith only [sine_strict (half_pos hp)]
  have ha := pow_le_pow_left₀ (by positivity) h 2
  have hE : (n:ℝ) ≤ pitch n ^ 2 * E := by
    exact (wave_prefix_energy hn).symm.le.trans (mul_le_mul_of_nonneg_right ha he)
  rw [div_le_iff₀ (by positivity : 0 < π^2)]
  change (n:ℝ)^3 ≤ E * π^2
  calc
    _ = (n:ℝ) * (n:ℝ)^2 := by ring
    _ ≤ pitch n ^ 2 * E * (n:ℝ)^2 := mul_le_mul_of_nonneg_right hE (sq_nonneg _)
    _ = E * (pitch n * n)^2 := by ring
    _ = E * π^2 := by rw [pitch_mul hn]

end LatinFloor
end
