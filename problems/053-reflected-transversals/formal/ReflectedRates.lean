import LSBounds

/-! Scaled coefficients for edges of size at least d+1. -/
namespace Reflected
open CriticalJoin.Lines
set_option autoImplicit false
set_option maxHeartbeats 900000
noncomputable section

/-- The surplus of line d at a column of size d+1, divided by d²+1. -/
def gain (d : ℕ) : ℝ := ((2 * (d : ℝ) + 1) * b d - 1) / ((d : ℝ)^2 + 1)
def vertex (d : ℕ) : ℝ := a d + ((d : ℝ) - 1) * gain d
def edge (d : ℕ) : ℝ := ((d : ℝ) + 1) * b d - (d : ℝ) * gain d

private theorem denom (d : ℕ) : (0 : ℝ) < (d : ℝ)^2 + 1 :=
  add_pos_of_nonneg_of_pos (sq_nonneg _) zero_lt_one

private theorem scale (d : ℕ) :
    ((d : ℝ)^2 + 1) * gain d = (2 * (d : ℝ) + 1) * b d - 1 :=
  mul_div_cancel₀ _ (denom d).ne'

theorem gain_pos {d : ℕ} (hd : 4 ≤ d) : 0 < gain d := by
  apply div_pos _ (denom d)
  linarith only [scaled_lower hd, b_pos hd]

theorem vertex_pos {d : ℕ} (hd : 4 ≤ d) : 0 < vertex d := by
  have h : (4 : ℝ) ≤ d := by exact_mod_cast hd
  exact add_pos (a_pos hd) (mul_pos (by linarith only [h]) (gain_pos hd))

theorem normalized (d : ℕ) :
    vertex d + ((d : ℝ) + 1) * edge d = (d : ℝ) + 1 := by
  unfold vertex edge
  linarith only [normalize d, scale d]

/-- At degree d+1 the new and old lines pay the same. The new point price
is strictly higher, by exactly the drop in the old slopes divided by d²+1. -/
theorem step {d : ℕ} (hd : 4 ≤ d) :
    ((d : ℝ)^2 + 1) * (edge d - ((d : ℝ) + 1) * b (d+1)) = D (d+1) := by
  have e := P_D (show 5 ≤ d+1 by omega)
  rw [P, Nat.cast_succ, Nat.succ_sub_one] at e
  have f : ((d : ℝ)^2 + 1) * gain d =
      ((d : ℝ)^2 + d + 1) * (b d - b (d+1)) := by
    rw [scale]
    rw [D, Nat.succ_sub_one] at e
    linarith only [e]
  rw [edge, D, Nat.succ_sub_one]
  linarith only [congrArg (fun z : ℝ => (d : ℝ) * z) f]

theorem drop {d : ℕ} (hd : 4 ≤ d) :
    0 < edge d - ((d : ℝ) + 1) * b (d+1) := by
  apply pos_of_mul_pos_right _ (denom d).le
  rw [step hd]
  exact D_pos (by omega)

theorem edge_pos {d : ℕ} (hd : 4 ≤ d) : 0 < edge d := by
  have h := mul_pos (add_pos_of_nonneg_of_pos (Nat.cast_nonneg d : (0 : ℝ) ≤ d) zero_lt_one)
    (b_pos (show 4 ≤ d+1 by omega))
  exact h.trans (sub_pos.mp (drop hd))

private theorem high {d : ℕ} (hd : 5 ≤ d) : 1 ≤ a d := by
  induction d with
  | zero => omega
  | succ d ih =>
    by_cases h : 5 ≤ d
    · have up := mul_nonneg (Nat.cast_nonneg d : (0 : ℝ) ≤ d)
        (D_pos (show 5 ≤ d+1 by omega)).le
      rw [D, Nat.succ_sub_one] at up
      rw [a_step hd, Nat.cast_succ, Nat.succ_sub_one, add_sub_cancel_right]
      exact (ih h).trans (le_add_of_nonneg_right up)
    · have eq : d + 1 = 5 := by omega
      rw [eq, a_five]
      norm_num

/-- The gain from a heavy disjoint choice pays even the relaxed conflict count. -/
theorem pays {d : ℕ} (hd : 4 ≤ d) :
    ((d : ℝ)^2 + 1) * gain d ≤
      2 * a d + ((d : ℝ) + 1) * b d * d - ((d : ℝ) + 1) := by
  rw [scale]
  by_cases h : 5 ≤ d
  · have t : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
    have p := P_pos (d+1)
    rw [P, Nat.cast_succ] at p
    have big := mul_nonneg p.le (sub_nonneg.mpr (high h))
    unfold a at big ⊢
    apply le_of_mul_le_mul_left _ (pow_pos t 2)
    linarith only [big]
  · have eq : d = 4 := by omega
    rw [eq, b_four, a_four]
    norm_num

theorem small :
    vertex 4 = 55/51 ∧ edge 4 = 40/51 ∧
    vertex 5 = 2292/1911 ∧ edge 5 = 1529/1911 := by
  norm_num [vertex, edge, gain, a_four, b_four, a_five, b_five]

end
end Reflected
