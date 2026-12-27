module

public import Lemma036.FirstRow

@[expose] public section

open Real LatinRectangle
noncomputable section
namespace LatinFloor

variable {k n : ℕ} {a : ℝ}

/-- Recenter (1a) at any target a. The correction splits into the
rounding slack and an order-n² term, both useful at the endpoint. -/
theorem recentered (hk : 0 < k) (hn : 2 ≤ n) (R : Rectangle k n) (a : ℝ) :
    (6 / π^2 - a) / 12 * (n:ℝ)^3 +
      (n:ℝ) / 24 * ((2*(n:ℝ)-1) * (a*n-k) + (a*n-3)) ≤ (imbalance R : ℝ) := by
  have hn' : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  refine le_trans (le_of_eq ?_) (finite_lower hk hn R)
  field_simp
  ring

theorem proportion_bound (hk : 0 < k) (hn : 2 ≤ n)
    (hh : (k:ℝ) ≤ a*n) (ha : 3 ≤ a*n) (R : Rectangle k n) :
    (6 / π^2 - a) / 12 * (n:ℝ)^3 ≤ (imbalance R : ℝ) := by
  have hn' : (2:ℝ) ≤ n := by exact_mod_cast hn
  have h₁ : 0 ≤ 2*(n:ℝ)-1 := by linarith
  have h₂ := sub_nonneg.mpr hh
  have h₃ := sub_nonneg.mpr ha
  exact le_trans (le_add_of_nonneg_right (by positivity)) (recentered hk hn R a)

/-- A purely finite statement valid up to and including the cutoff. -/
theorem endpoint_bound (hk : 0 < k) (hn : 24 ≤ n)
    (hh : (k:ℝ) ≤ (6/π^2)*n) (R : Rectangle k n) :
    (n:ℝ)^2 / 96 ≤ (imbalance R : ℝ) := by
  have hn' : (24:ℝ) ≤ n := by exact_mod_cast hn
  have h₀ := recentered hk (by omega) R (6/π^2)
  rw [sub_self, zero_div, zero_mul, zero_add] at h₀
  have h₁ : 0 ≤ (2*(n:ℝ)-1) * (6/π^2*n - k) :=
    mul_nonneg (by linarith) (sub_nonneg.mpr hh)
  have h₂ := mul_le_mul_of_nonneg_right cutoff_bounds.1 (Nat.cast_nonneg (α := ℝ) n)
  have h₃ : (n:ℝ)/4 ≤ (2*(n:ℝ)-1) * (6/π^2*n-k) + (6/π^2*n-3) := by
    linarith only [h₁,h₂,hn']
  refine le_trans ?_ h₀
  calc
    _ = (n:ℝ)/24 * ((n:ℝ)/4) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left h₃ (by positivity)

theorem endpoint_floor (hn : 24 ≤ n)
    (R : Rectangle ⌊(6/π^2)*n⌋₊ n) :
    (n:ℝ)^2 / 96 ≤ (imbalance R : ℝ) := by
  have hn' : (24:ℝ) ≤ n := by exact_mod_cast hn
  have h := mul_le_mul_of_nonneg_right cutoff_bounds.1 (Nat.cast_nonneg (α := ℝ) n)
  apply endpoint_bound _ hn (Nat.floor_le (by positivity)) R
  apply Nat.floor_pos.mpr
  linarith only [hn',h]

end LatinFloor
end
