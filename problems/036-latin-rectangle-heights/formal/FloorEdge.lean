import EntryCubic

open Real LatinRectangle
noncomputable section
namespace LatinFloor

/-- The floor at the critical ratio is an admissible height.
Only the lower exponent two is asserted at this endpoint. -/
theorem floor_boundary (n : ℕ) (hn : 24 ≤ n) :
    2 ≤ ⌊6/π^2*n⌋₊ ∧
    (∀ R : Rectangle ⌊6/π^2*n⌋₊ n, (n:ℝ)^2/96 ≤ (imbalance R : ℝ)) ∧
    ∃ B : Rectangle ⌊6/π^2*n⌋₊ n,
      (imbalance B : ℝ) ≤ 2^54*(n:ℝ)^3 ∧
      ∀ R : Rectangle ⌊6/π^2*n⌋₊ n, imbalance B ≤ imbalance R := by
  have hn' : (24:ℝ) ≤ n := by exact_mod_cast hn
  have hh := mul_le_mul_of_nonneg_right cutoff_bounds.1 (Nat.cast_nonneg (α := ℝ) n)
  have hf := Nat.lt_floor_add_one (6/π^2*n)
  have hk : 2 ≤ ⌊6/π^2*n⌋₊ := by
    have h : (2:ℝ) ≤ (⌊6/π^2*n⌋₊ : ℝ) := by linarith only [hn',hh,hf]
    exact_mod_cast h
  exact ⟨hk,endpoint_floor hn,
    (finite_window (le_rfl : 6/π^2 ≤ 6/π^2) (by omega) (by linarith only [hn',hh])
      hk (Nat.floor_le (by positivity))).2⟩

end LatinFloor
end
