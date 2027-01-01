import LSCoeffs

/- Two monotonicities. The slopes decrease, while r times the slope increases. -/
namespace CriticalJoin.Lines
set_option autoImplicit false
set_option maxHeartbeats 650000

theorem b_five : b 5 = 23 / 147 := by
  rw [b_next 4 le_rfl, b_four]
  norm_num [P]

theorem a_five : a 5 = 160 / 147 := by norm_num [a, b_five]

private theorem decrease {r : ℕ} (hr : 5 ≤ r)
    (old : 3/4 ≤ ((r : ℝ)-1) * b (r-1)) : 0 < D r := by
  have rr : (5 : ℝ) ≤ r := by exact_mod_cast hr
  have bp : 0 < b (r-1) :=
    pos_of_mul_pos_right (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 3/4) old)
      (by linarith only [rr])
  apply pos_of_mul_pos_right _ (P_pos r).le
  rw [P_D hr]
  linarith only [bp, old]

private theorem increase {r : ℕ} (hr : 5 ≤ r)
    (guard : (r : ℝ)-1 < ((r : ℝ)+1) * a (r-1)) :
    ((r : ℝ)-1) * b (r-1) < (r : ℝ) * b r := by
  have rr : (5 : ℝ) ≤ r := by exact_mod_cast hr
  have e : P r * ((r : ℝ) * b r - ((r : ℝ)-1) * b (r-1)) =
      (r : ℝ) - ((r : ℝ)^2-1) * b (r-1) := by
    rw [mul_sub, mul_left_comm (P r) (r : ℝ), b_mul hr]
    unfold P
    ring
  apply sub_pos.mp
  apply pos_of_mul_pos_right _ (P_pos r).le
  rw [e]
  apply pos_of_mul_pos_right _ (by linarith only [rr] : 0 ≤ (r : ℝ)-1)
  unfold a at guard
  rw [pred_cast hr] at guard
  linarith only [guard]

private theorem band {r : ℕ} (hr : 4 ≤ r) :
    (3 : ℝ)/4 ≤ (r : ℝ) * b r ∧ 0 < a r ∧ (5 ≤ r → 1 < a r) := by
  induction r with
  | zero => omega
  | succ n ih =>
    by_cases hn : 4 ≤ n
    · obtain ⟨old, pos, high⟩ := ih hn
      have gate : (n : ℝ) < ((n : ℝ)+2) * a n := by
        by_cases hn5 : 5 ≤ n
        · have hn' : 0 ≤ (n : ℝ) := Nat.cast_nonneg _
          have lt := mul_lt_mul_of_pos_left (high hn5) (by linarith only [hn'] : 0 < (n : ℝ)+2)
          linarith only [lt]
        · have h4 : n = 4 := by omega
          rw [h4,a_four]
          norm_num
      have hr5 : 5 ≤ n+1 := by omega
      have up := increase hr5 (by
        rw [Nat.succ_sub_one, Nat.cast_succ]
        linarith only [gate])
      have down := decrease hr5 (by
        rw [Nat.succ_sub_one, Nat.cast_succ]
        linarith only [old])
      have scaled : 3/4 ≤ ((n+1 : ℕ) : ℝ) * b (n+1) := by
        apply le_trans _ up.le
        rw [Nat.succ_sub_one, Nat.cast_succ]
        linarith only [old]
      have gain : a n < a (n+1) := by
        have hnr : (4 : ℝ) ≤ n := by exact_mod_cast hn
        have step : a (n+1) = a n + (n : ℝ) * D (n+1) := by
          rw [a_step hr5, Nat.cast_succ, add_sub_cancel_right, D, Nat.succ_sub_one]
        rw [step]
        exact lt_add_of_pos_right _ (mul_pos (by linarith only [hnr]) down)
      refine ⟨scaled, pos.trans gain, fun _ => ?_⟩
      by_cases hn5 : 5 ≤ n
      · exact (high hn5).trans gain
      · have h5 : n + 1 = 5 := by omega
        rw [h5,a_five]
        norm_num
    · have h4 : n + 1 = 4 := by omega
      rw [h4, b_four, a_four]
      norm_num

theorem a_pos {r : ℕ} (hr : 4 ≤ r) : 0 < a r := (band hr).2.1

theorem scaled_lower {r : ℕ} (hr : 4 ≤ r) : (3 : ℝ)/4 ≤ (r : ℝ) * b r :=
  (band hr).1

theorem b_pos {r : ℕ} (hr : 4 ≤ r) : 0 < b r :=
  pos_of_mul_pos_right (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 3/4) (scaled_lower hr))
    (Nat.cast_nonneg _)

theorem scaled_upper {r : ℕ} (hr : 4 ≤ r) : (r : ℝ) * b r < 1 := by
  have ar := a_pos hr
  unfold a at ar
  apply sub_pos.mp
  apply pos_of_mul_pos_right _ (Nat.cast_nonneg r : (0 : ℝ) ≤ r)
  linarith only [ar]

theorem C_pos {r : ℕ} (hr : 4 ≤ r) : 0 < C r :=
  div_pos (sub_pos.mpr (scaled_upper hr)) (P_pos r)

theorem D_pos {r : ℕ} (hr : 5 ≤ r) : 0 < D r := by
  have h := scaled_lower (r := r-1) (by omega)
  rw [pred_cast hr] at h
  exact decrease hr h

theorem scaled_increase {r : ℕ} (hr : 5 ≤ r) :
    ((r : ℝ)-1) * b (r-1) < (r : ℝ) * b r := by
  apply increase hr
  by_cases h : 5 ≤ r-1
  · have rr : (5 : ℝ) ≤ r := by exact_mod_cast hr
    have inc := mul_lt_mul_of_pos_left ((band (r := r-1) (by omega)).2.2 h)
      (by linarith only [rr] : 0 < (r : ℝ)+1)
    linarith only [inc]
  · have h5 : r = 5 := by omega
    rw [h5, show (5 : ℕ)-1 = 4 by rfl, a_four]
    norm_num

theorem D_small {r : ℕ} (hr : 5 ≤ r) : ((r : ℝ)-2) * D r < b r := by
  have rr : (5 : ℝ) ≤ r := by exact_mod_cast hr
  have e : ((r : ℝ)-1) * (((r : ℝ)-2) * D r) = (2 * (r : ℝ)-1) * b r - 1 := by
    unfold D
    calc
      _ = (1 + ((r : ℝ)-1) * ((r : ℝ)-2) * b (r-1)) - P r * b r +
          ((2 * (r : ℝ)-1) * b r - 1) := by unfold P; ring
      _ = _ := by rw [b_mul hr, sub_self, zero_add]
  apply lt_of_mul_lt_mul_left _ (by linarith only [rr] : 0 ≤ (r : ℝ)-1)
  rw [e]
  linarith only [scaled_upper (r := r) (by omega)]

theorem D_three {r : ℕ} (hr : 5 ≤ r) : (2 * (r : ℝ)-1) * D r < 3 * b r := by
  have rr : (5 : ℝ) ≤ r := by exact_mod_cast hr
  have le : 2 * (r : ℝ)-1 ≤ 3 * ((r : ℝ)-2) := by linarith only [rr]
  linarith only [mul_le_mul_of_nonneg_right le (D_pos hr).le, D_small hr]

end CriticalJoin.Lines
