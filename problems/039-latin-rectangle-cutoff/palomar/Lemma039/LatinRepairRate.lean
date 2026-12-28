module

public import Lemma039.LatinRepairReference

@[expose] public section

/-! Quantitative error estimates for the repair alone. -/
open LatinGrid LatinRectangle
noncomputable section
namespace LatinRepair
variable {k n q s t w : ℕ}

/-- A bound for the repair contribution in units of n³. -/
theorem price (hk : k ≤ n) (hn : 0 < n) :
    cost k n t w / (n:ℚ)^3 ≤ (160*(w:ℚ)^2 + 6*t*w)/n := by
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  unfold cost
  linarith only [mul_le_mul_of_nonneg_right (show (k:ℚ) ≤ n by exact_mod_cast hk)
    (show 0 ≤ (n:ℚ)^2*w^2 by positivity)]

/-- This also covers widths growing faster than the fourth root. No choice
of sample or distribution is made here. -/
theorem tolerance (hk : k ≤ n) (hn : 0 < n)
    (ht : t^2 ≤ 4*n) {ε : ℝ} (he : 0 ≤ ε) (hw : (w:ℝ)^2 ≤ ε^2*n) :
    (cost k n t w:ℝ) / (n:ℝ)^3 ≤ 160*ε^2 + 12*ε := by
  have h := (Rat.cast_le (K:=ℝ)).mpr (price (w:=w) (t:=t) hk hn)
  push_cast at h
  have hh : (t:ℝ)^2 ≤ 4*n := by exact_mod_cast ht
  have sq : ((t:ℝ)*w)^2 ≤ (2*ε*n)^2 := by
    rw [mul_pow]
    exact (mul_le_mul hh hw (sq_nonneg _) (by positivity)).trans_eq (by ring)
  have tw : (t:ℝ)*w ≤ 2*ε*n := (sq_le_sq₀ (by positivity) (by positivity)).mp sq
  refine h.trans ?_
  rw [div_le_iff₀ (by positivity)]
  linarith only [hw,tw]

/-- An explicit 1/s bound with s at fourth-root scale. -/
theorem fourth_price (hk : k ≤ n) (hn : 0 < n)
    (hs : 0 < s) (hu : s^4 ≤ 16*n) (q : ℕ) :
    cost k n (s^2) (width q s) / (n:ℚ)^3 ≤
      (2560*(262144*(q:ℚ)^2)^2 + 96*(262144*(q:ℚ)^2))/s := by
  refine (price hk hn).trans ?_
  rw [div_le_div_iff₀ (by positivity) (by positivity),width_cast]
  push_cast
  have v : (s:ℚ)^3 ≤ 16*n := by
    exact_mod_cast (Nat.pow_le_pow_right hs (show 3 ≤ 4 by decide)).trans hu
  linarith only [mul_le_mul_of_nonneg_right v (show 0 ≤ (q:ℚ)^4 by positivity),
    mul_le_mul_of_nonneg_right (show (s:ℚ)^4 ≤ 16*n by exact_mod_cast hu) (sq_nonneg (q:ℚ))]

/-- Choosing the least fourth-root integer needs no asymptotic hypotheses. -/
theorem fourth_rate (P : Layout k n) (hc : Capacity P q s)
    (hq : 2 ≤ q) (hs : 0 < s) (hw : 4 * width q s ≤ n)
    (hl : (s-1)^4 < n) (hn : n ≤ s^4) :
    ∃ R : Rectangle k n, Good P R (s^2) (width q s) ∧
      |imbalance R - raw P| / (n:ℚ)^3 ≤
        (2560*(262144*(q:ℚ)^2)^2 + 96*(262144*(q:ℚ)^2))/s := by
  have hkn := height P hc hq hs hw
  have hks : k ≤ (s^2)^2 := by rw [← pow_mul]; exact hkn.le.trans hn
  obtain ⟨R,hR⟩ := repair P hc hq hs hw (power_budget hs hn) (by positivity) hks
  have hn' : 0 < n := by omega
  have hu : s^4 ≤ 16*n := by
    by_cases hh : s = 1
    · subst s
      norm_num
      omega
    calc
      s^4 ≤ (2*(s-1))^4 := Nat.pow_le_pow_left (by omega) _
      _ = 16 * (s-1)^4 := by rw [mul_pow]; rfl
      _ ≤ 16*n := Nat.mul_le_mul_left _ hl.le
  exact ⟨R,hR,(div_le_div_of_nonneg_right hR.2.2 (by positivity)).trans
    (fourth_price hkn.le hn' hs hu q)⟩

end LatinRepair
end
