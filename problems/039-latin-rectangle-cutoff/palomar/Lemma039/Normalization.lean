module

public import Lemma039.SelectionSpec
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

@[expose] public section

open Filter LatinRectangle

namespace LatinSelect

theorem normalized {K ε : ℝ} (hK : 0 < K) (he : 0 < ε) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ k : ℕ, ∀ L : Rectangle k n,
      (imbalance L : ℝ) ≤ K * (n : ℝ)^2 * Real.sqrt n * (Real.log n)^4 → score L < ε := by
  have hlim := (isLittleO_log_rpow_rpow_atTop ((4 : ℕ) : ℝ)
    (show (0 : ℝ) < 1 / 2 from one_half_pos)).tendsto_div_nhds_zero.comp
      tendsto_natCast_atTop_atTop
  obtain ⟨N, hN⟩ := eventually_atTop.1
    ((hlim.eventually_lt_const (div_pos he hK)).and (eventually_gt_atTop (0 : ℕ)))
  refine ⟨N, ?_⟩
  intro n hn k L hL
  obtain ⟨hlog, hn0⟩ := hN n hn
  have hx : (0 : ℝ) < n := Nat.cast_pos.mpr hn0
  have hs := Real.sqrt_pos.mpr hx
  change Real.log (n : ℝ) ^ ((4 : ℕ) : ℝ) / (n : ℝ) ^ (1 / (2 : ℝ)) < ε / K at hlog
  rw [Real.rpow_natCast, ← Real.sqrt_eq_rpow] at hlog
  have hsmall := (div_lt_div_iff₀ hs hK).mp hlog
  unfold score
  refine (div_lt_iff₀ (pow_pos hx 3)).mpr (lt_of_le_of_lt hL ?_)
  calc
    K * (n : ℝ)^2 * Real.sqrt n * (Real.log n)^4 =
        (Real.log n ^ 4 * K) * ((n : ℝ)^2 * Real.sqrt n) := by ac_rfl
    _ < (ε * Real.sqrt n) * ((n : ℝ)^2 * Real.sqrt n) :=
      mul_lt_mul_of_pos_right hsmall (mul_pos (pow_pos hx 2) hs)
    _ = ε * ((n : ℝ)^2 * (Real.sqrt n)^2) := by rw [sq (Real.sqrt n)]; ac_rfl
    _ = ε * (n : ℝ)^3 := by rw [Real.sq_sqrt hx.le, pow_succ (n : ℝ) 2]

end LatinSelect
