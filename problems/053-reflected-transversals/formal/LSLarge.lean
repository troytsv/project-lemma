import LSColumn

namespace CriticalJoin.Lines.Scalar
set_option autoImplicit false
set_option maxHeartbeats 650000
variable {r : ℕ} {s x : ℝ}

/-- This is the only place where a whole unit above r is used.
The weak payment comparison is enough. -/
theorem spare (hr : 5 ≤ r) (size : (r : ℝ)+1 ≤ s)
    (hx : 0 < x) (pay : a r*x + b r*s ≤ 1) : 3*x < 1 - (r : ℝ)*x := by
  have bpos := b_pos (r := r) (by omega)
  have pc : 0 < P r * C r := mul_pos (P_pos r) (C_pos (by omega))
  have nonneg : 0 ≤ slack r s x := by rw [slack_eq]; exact sub_nonneg.mpr pay
  have gap : b r ≤ P r*C r*(1-r*x) :=
    calc
      _ = b r * 1 := (mul_one _).symm
      _ ≤ b r * (s-r) := mul_le_mul_of_nonneg_left (by linarith only [size]) bpos.le
      _ ≤ _ := sub_nonneg.mp nonneg
  have pos := pos_of_mul_pos_right (bpos.trans_le gap) pc.le
  have high : 3 * (P r*C r) ≤ (r : ℝ)*b r := by
    rw [P_C]
    linarith only [scaled_lower (r := r) (by omega)]
  apply lt_of_mul_lt_mul_left _ pc.le
  calc
    _ = 3 * (P r*C r) * x := by ring
    _ ≤ (r : ℝ)*b r*x := mul_le_mul_of_nonneg_right high hx.le
    _ = b r * (r*x) := by ring
    _ < b r := by
      have step := mul_lt_mul_of_pos_left (sub_pos.mp pos) bpos
      simpa only [mul_one] using step
    _ ≤ _ := gap

private theorem surplus (hr : 5 ≤ r) (hx : 0 < x) (room : 3*x < 1 - (r : ℝ)*x) :
    0 ≤ b r - P r*C r*x - P r*D r*x := by
  have identity : b r - P r*C r*x - P r*D r*x =
      b r * (1-r*x+x) - (2*(r : ℝ)-1)*D r*x := by
    rw [P_C, P_D hr]
    unfold D
    ring
  rw [identity]
  apply sub_nonneg.mpr
  calc
    _ ≤ 3*b r*x := mul_le_mul_of_nonneg_right (D_three hr).le hx.le
    _ = b r*(3*x) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith only [hx,room]) (b_pos (by omega)).le

/-- Above the step, even the signed bound is strict. -/
theorem large (hr : 5 ≤ r) (size : (r : ℝ)+1 ≤ s)
    (hx : 0 < x) (one : x ≤ 1) (pay : a r*x + b r*s ≤ 1) :
    d s x * T r s x < x * V r s x := by
  have rr : (5 : ℝ) ≤ r := by exact_mod_cast hr
  have sep : 0 < s - r := by linarith only [size]
  have room := spare hr size hx pay
  have ample : 0 ≤ d s x - P r*x := by
    rw [d_difference]
    exact add_nonneg (mul_nonneg (Nat.cast_nonneg _) (by linarith only [room,hx]))
      (mul_nonneg sep.le (sub_nonneg.mpr one))
  have unspent : 0 ≤ slack r s x := by rw [slack_eq]; exact sub_nonneg.mpr pay
  have cap : 0 ≤ d s x := le_trans zero_le_one (d_lower (by linarith only [size,rr]) one)
  have correction : 0 < d s x * (b r - P r*C r*x) - P r*D r*s*x*(1-x) := by
    have e : d s x * (b r - P r*C r*x) - P r*D r*s*x*(1-x) =
        d s x * (b r - P r*C r*x - P r*D r*x) + P r*D r*(x*x) := by
      unfold d
      ring
    rw [e]
    exact add_pos_of_nonneg_of_pos (mul_nonneg cap (surplus hr hx room))
      (mul_pos (mul_pos (P_pos r) (D_pos hr)) (mul_pos hx hx))
  apply sub_pos.mp
  apply pos_of_mul_pos_right _ (P_pos r).le
  rw [factor hr]
  exact add_pos_of_nonneg_of_pos (mul_nonneg ample unspent) (mul_pos sep correction)

end CriticalJoin.Lines.Scalar
