module

public import Lemma039.RateWire
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Nat.Choose.Bounds

@[expose] public section

namespace LatinBridge

theorem draw_envelope (E : Type) [Fintype E] [Nonempty E] {k n s : ℕ}
    (hk : k ≤ n) (hs : 0 < s) (hn : n ≤ s^4) (hD : spread E ≤ s) :
    (k:ℝ)*n*(Fintype.card E:ℝ)^2/2 +
      2*spread E*Real.sqrt k*(n.choose 2:ℝ) ≤
    4*(n:ℝ)^2*(s:ℝ)^2*(LatinGrid.width (2*Fintype.card E) s:ℝ) := by
  let w : ℝ := LatinGrid.width (2*Fintype.card E) s
  have hw : 0 ≤ w := Nat.cast_nonneg _
  have hS : (1:ℝ) ≤ s := by exact_mod_cast (show 1 ≤ s from hs)
  have hSw := mul_le_mul_of_nonneg_left hS (sq_nonneg (Fintype.card E:ℝ))
  have hsize : (Fintype.card E:ℝ)^2 ≤ w := by
    unfold w LatinGrid.width
    push_cast
    linarith only [hSw, sq_nonneg (Fintype.card E:ℝ)]
  have hpad : spread E ≤ w := by
    have hC : 1 ≤ 262144*(2*Fintype.card E)^2 := by
      have : 0 < Fintype.card E := Fintype.card_pos
      exact (show 0 < 262144*(2*Fintype.card E)^2 by positivity)
    apply hD.trans
    unfold w LatinGrid.width
    exact_mod_cast (show s ≤ 262144 * (2*Fintype.card E)^2*s by
      simpa only [one_mul] using Nat.mul_le_mul_right s hC)
  have hroot : Real.sqrt k ≤ (s:ℝ)^2 := by
    refine Real.sqrt_le_iff.mpr ⟨sq_nonneg _, ?_⟩
    rw [← pow_mul]
    exact_mod_cast hk.trans hn
  have hchoose : (n.choose 2:ℝ) ≤ (n:ℝ)^2 := by exact_mod_cast Nat.choose_le_pow n 2
  have hkn : (k:ℝ)*n ≤ (n:ℝ)^2 := by
    rw [sq]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hk) (Nat.cast_nonneg _)
  have hfirst := mul_le_mul hkn hsize (sq_nonneg _) (sq_nonneg _)
  have hsecond := mul_le_mul
    (mul_le_mul (mul_le_mul_of_nonneg_left hpad (by norm_num : (0:ℝ) ≤ 2))
      hroot (Real.sqrt_nonneg _) (by positivity))
    hchoose (Nat.cast_nonneg _) (by positivity)
  have hscale := mul_le_mul_of_nonneg_left (one_le_pow₀ hS (n := 2))
    (show 0 ≤ (n:ℝ)^2*w by positivity)
  change _ ≤ 4*(n:ℝ)^2*(s:ℝ)^2*w
  linarith only [hfirst, hsecond, hscale, show 0 ≤ (n:ℝ)^2*w by positivity]

end LatinBridge
