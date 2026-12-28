module

public import Lemma039.LatinRepairRate

@[expose] public section

namespace LatinBridge

/-- Keep the second power of the scale in the quadratic width term. -/
theorem repair_price_sharp {n k s q : ℕ} (hk : k ≤ n) (hn : 0 < n)
    (hs : 0 < s) (hu : s^4 ≤ 16*n) :
    LatinRepair.cost k n (s^2) (LatinGrid.width q s) / (n:ℚ)^3 ≤
      (2560*(262144*(q:ℚ)^2)^2 + 96*(262144*(q:ℚ)^2)*s)/(s:ℚ)^2 := by
  refine (LatinRepair.price hk hn).trans ?_
  rw [div_le_div_iff₀ (by positivity) (by positivity), LatinGrid.width_cast]
  push_cast
  have v : (s:ℚ)^4 ≤ 16*n := by exact_mod_cast hu
  linarith only [mul_le_mul_of_nonneg_right v (show 0 ≤ (q:ℚ)^4 by positivity),
    mul_le_mul_of_nonneg_right v (show 0 ≤ (q:ℚ)^2*s by positivity)]

theorem repair_price {n k s q : ℕ} {δ : ℝ} (hk : k ≤ n) (hn : 0 < n)
    (hs : 0 < s) (hu : s^4 ≤ 16*n) (hd : 0 < δ) (hd1 : δ ≤ 1)
    (h : 512*(262144*(q:ℝ)^2) ≤ δ*s) :
    (LatinRepair.cost k n (s^2) (LatinGrid.width q s) : ℝ) / (n:ℝ)^3 ≤ δ/3 := by
  have bound := (Rat.cast_le (K:=ℝ)).mpr (repair_price_sharp (q:=q) hk hn hs hu)
  push_cast at bound
  refine bound.trans ?_
  rw [div_le_iff₀ (by positivity)]
  have sq := (sq_le_sq₀ (by positivity) (by positivity)).mpr h
  have linear := mul_le_mul_of_nonneg_right h (show 0 ≤ (s:ℝ) by positivity)
  have small := mul_le_mul_of_nonneg_right hd1 (show 0 ≤ δ*(s:ℝ)^2 by positivity)
  linarith only [sq, linear, small, show 0 ≤ δ*(s:ℝ)^2 by positivity]

end LatinBridge
