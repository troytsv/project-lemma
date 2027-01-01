import LSBounds

/- Work with real sizes long enough to expose where the integral step is needed. -/
namespace CriticalJoin.Lines.Scalar
set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section

def d (s x : ℝ) : ℝ := s - (s-1)*x
def T (r : ℕ) (s x : ℝ) : ℝ := D r * (s - ((r : ℝ)-1)) * x + C r * (s*x-1)
def V (r : ℕ) (s x : ℝ) : ℝ := a (r-1) * x + b (r-1) * s - 1
def slack (r : ℕ) (s x : ℝ) : ℝ := P r * C r * (1 - (r : ℝ)*x) - b r * (s-r)

variable {r : ℕ} {s x : ℝ}

theorem d_lower (hs : 1 ≤ s) (hx : x ≤ 1) : 1 ≤ d s x := by
  unfold d
  linarith only [mul_nonneg (sub_nonneg.mpr hs) (sub_nonneg.mpr hx)]

theorem slack_eq (r : ℕ) (s x : ℝ) : slack r s x = 1 - (a r*x + b r*s) := by
  unfold slack
  rw [P_C]
  unfold a
  ring

private theorem previous (hr : 5 ≤ r) (s x : ℝ) :
    V r s x = -slack r s x + D r * (s - ((r : ℝ)-1)*x) := by
  rw [slack_eq, a_step hr]
  unfold V D
  ring

/-- After removing the contact term, the remaining correction has factor s-r. -/
theorem factor (hr : 5 ≤ r) (s x : ℝ) :
    P r * (x * V r s x - d s x * T r s x) =
      (d s x - P r*x) * slack r s x +
      (s-r) * (d s x * (b r - P r*C r*x) - P r*D r*s*x*(1-x)) := by
  rw [previous hr]
  unfold d T slack
  ring

theorem d_difference (r : ℕ) (s x : ℝ) :
    d s x - P r*x = (r : ℝ)*(1-r*x) + (s-r)*(1-x) := by
  unfold d P
  ring

/-- Identity at the step size. There is no restriction on x here. -/
theorem square (hr : 5 ≤ r) (x : ℝ) :
    x * V r r x - d r x * T r r x = C r * (r : ℝ) * (1-r*x)^2 := by
  apply mul_left_cancel₀ (P_pos r).ne'
  rw [factor hr, d_difference]
  unfold slack
  ring

theorem middle (hr : 5 ≤ r) (x : ℝ) : d r x * T r r x ≤ x * V r r x := by
  apply sub_nonneg.mp
  rw [square hr]
  exact mul_nonneg (mul_nonneg (C_pos (r := r) (by omega)).le
    (Nat.cast_nonneg r)) (sq_nonneg _)

theorem small_gap (hr : 5 ≤ r) (s x : ℝ) :
    V r s x - P r*T r s x =
      ((r : ℝ)*b r - s*b (r-1))*(s*x-1) +
      ((r : ℝ)-1-s)*x*((r : ℝ)-s)*b (r-1) := by
  have e : P r * T r s x =
      P r * D r * (s-((r : ℝ)-1)) * x + P r * C r * (s*x-1) := by
    unfold T
    ring
  rw [e, P_D hr, P_C]
  unfold V a
  rw [pred_cast hr]
  ring

/-- For positive credit below the old contact point, s*x exceeds one. -/
theorem small (hr : 5 ≤ r) (hs : 1 ≤ s) (size : s ≤ (r : ℝ)-1)
    (hx : 0 < x) (ht : 0 < T r s x) : d s x * T r s x ≤ x * V r s x := by
  have sx : 1 < s*x := by
    by_contra! no
    have l := mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos (D_pos hr).le (sub_nonpos.mpr size)) hx.le
    have u := mul_nonpos_of_nonneg_of_nonpos (C_pos (r := r) (by omega)).le
      (sub_nonpos.mpr no)
    exact not_lt_of_ge (add_nonpos l u) ht
  have sp : 0 < s := by linarith only [hs]
  have ss : s*s ≤ P r := by
    have rr : (5 : ℝ) ≤ r := by exact_mod_cast hr
    have h := mul_self_le_mul_self sp.le size
    unfold P
    linarith only [h,rr]
  have dx : d s x ≤ P r * x := by
    calc
      _ ≤ s := sub_le_self _ (mul_nonneg (sub_nonneg.mpr hs) hx.le)
      _ ≤ s*s*x := by linarith only [mul_le_mul_of_nonneg_left sx.le sp.le]
      _ ≤ _ := mul_le_mul_of_nonneg_right ss hx.le
  have bv : 0 < b (r-1) := b_pos (by omega)
  have cap : s*b (r-1) ≤ (r : ℝ)*b r :=
    (mul_le_mul_of_nonneg_right size bv.le).trans (scaled_increase hr).le
  have vt : P r*T r s x ≤ V r s x := by
    apply sub_nonneg.mp
    rw [small_gap hr]
    exact add_nonneg (mul_nonneg (sub_nonneg.mpr cap) (sub_nonneg.mpr sx.le))
      (mul_nonneg (mul_nonneg (mul_nonneg (sub_nonneg.mpr size) hx.le)
        (by linarith only [size])) bv.le)
  calc
    _ ≤ P r * x * T r s x := mul_le_mul_of_nonneg_right dx ht.le
    _ = x * (P r * T r s x) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left vt hx.le

end
end CriticalJoin.Lines.Scalar
