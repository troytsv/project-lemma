import RatePrice

namespace LatinBridge

/-- On the same dimensions and with the same t, both strip widths fit.
The square-root width fails even for arbitrarily large fourth powers.
This compares the repair charges only, with no lower bound on actual drift. -/
theorem width_rate_control {q u k : ℕ} (hq : 2 ≤ q) (hk : k ≤ u^4)
    (hu : 512 * (262144 * q^2) ≤ u) :
    4 * LatinGrid.width q u ≤ u^4 ∧
    4 * LatinGrid.width q (u^2) ≤ u^4 ∧
    (LatinRepair.cost k (u^4) (u^2) (LatinGrid.width q u) : ℝ) /
        ((u^4 : ℕ) : ℝ)^3 ≤ 1/3 ∧
    6 ≤ (LatinRepair.cost k (u^4) (u^2) (LatinGrid.width q (u^2)) : ℝ) /
        ((u^4 : ℕ) : ℝ)^3 := by
  have hq' : 0 < q := by omega
  have ha : 0 < 262144 * q^2 := by positivity
  have hu' : 0 < u := by omega
  have hsq : u ≤ u^2 := by
    simpa using Nat.pow_le_pow_right hu' (show 1 ≤ 2 by decide)
  have hw : 4 * LatinGrid.width q (u^2) ≤ u^4 := by
    unfold LatinGrid.width
    rw [← Nat.mul_assoc]
    calc
      _ ≤ u^2 * u^2 := Nat.mul_le_mul_right _ (by omega)
      _ = u^4 := by ring
  refine ⟨?_, hw, ?_, ?_⟩
  · exact (Nat.mul_le_mul_left 4 (Nat.mul_le_mul_left (262144 * q^2) hsq)).trans hw
  · apply repair_price (δ := 1) hk (by positivity) hu' (by omega) (by norm_num) le_rfl
    rw [one_mul]
    exact_mod_cast hu
  · have hw' : u^2 ≤ LatinGrid.width q (u^2) := by
      unfold LatinGrid.width
      simpa using Nat.mul_le_mul_right (u^2) (show 1 ≤ 262144 * q^2 from ha)
    have low : (u:ℝ)^2 ≤ (LatinGrid.width q (u^2) : ℝ) := by exact_mod_cast hw'
    rw [le_div_iff₀ (by positivity)]
    unfold LatinRepair.cost
    push_cast
    calc
      6 * ((u:ℝ)^4)^3 = 6 * ((u:ℝ)^4)^2 * (u:ℝ)^2 * (u:ℝ)^2 := by ring
      _ ≤ 6 * ((u:ℝ)^4)^2 * (u:ℝ)^2 * (LatinGrid.width q (u^2) : ℝ) :=
        mul_le_mul_of_nonneg_left low (by positivity)
      _ ≤ _ := le_add_of_nonneg_left (by positivity)

end LatinBridge
