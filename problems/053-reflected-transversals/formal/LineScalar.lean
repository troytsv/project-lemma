import LSLarge

namespace CriticalJoin.Lines
set_option autoImplicit false

theorem denominator {s : ℕ} {x : ℝ} (hs : 1 ≤ s) (one : x ≤ 1) :
    1 ≤ (s : ℝ) - ((s : ℝ)-1)*x :=
  Scalar.d_lower (by exact_mod_cast hs) one

/-- Closed payment boundary. All size arithmetic in the estimate is real.
Only the case split and the indices of the coefficients use natural numbers. -/
theorem scalar_closed {r s : ℕ} {x : ℝ} (hr : 5 ≤ r) (hs : 1 ≤ s)
    (hx : 0 < x) (one : x ≤ 1) (pay : a r*x + b r*(s : ℝ) ≤ 1) :
    ((s : ℝ) - ((s : ℝ)-1)*x) *
      (D r * ((s : ℝ) - ((r : ℝ)-1))*x + C r * ((s : ℝ)*x-1)) ≤
      x * max 0 (a (r-1)*x + b (r-1)*(s : ℝ) - 1) := by
  change Scalar.d s x * Scalar.T r s x ≤ x * max 0 (Scalar.V r s x)
  have size : (1 : ℝ) ≤ s := by exact_mod_cast hs
  by_cases ht : 0 < Scalar.T r s x
  · apply le_trans _ (mul_le_mul_of_nonneg_left (le_max_right _ _) hx.le)
    rcases lt_trichotomy s r with low | eq | high
    · have sep : (s : ℝ)+1 ≤ r := by exact_mod_cast (Nat.succ_le_of_lt low)
      exact Scalar.small hr size (by linarith only [sep]) hx ht
    · subst s
      exact Scalar.middle hr x
    · have sep : (r : ℝ)+1 ≤ s := by exact_mod_cast (Nat.succ_le_of_lt high)
      exact (Scalar.large hr sep hx one pay).le
  · exact le_trans (mul_nonpos_of_nonneg_of_nonpos
      (le_trans zero_le_one (Scalar.d_lower size one)) (not_lt.mp ht))
      (mul_nonneg hx.le (le_max_left _ _))

/-- The price sign needed for the disjoint choice step. -/
theorem scalar {r s : ℕ} {x : ℝ} (hr : 5 ≤ r) (hs : 1 ≤ s)
    (hx : 0 < x) (one : x ≤ 1) (pay : a r*x + b r*(s : ℝ) < 1) :
    ((s : ℝ) - ((s : ℝ)-1)*x) *
      (D r * ((s : ℝ) - ((r : ℝ)-1))*x + C r * ((s : ℝ)*x-1)) ≤
      x * max 0 (a (r-1)*x + b (r-1)*(s : ℝ) - 1) :=
  scalar_closed hr hs hx one pay.le

/-- The coefficients and the per-column estimate, at the same natural index. -/
theorem line_step {r : ℕ} (hr : 5 ≤ r) :
    a r = a (r-1) + ((r : ℝ)-1) * (b (r-1) - b r) ∧
    0 < a r ∧ 0 < b r ∧ 0 < D r ∧ 0 < C r ∧
    a r + ((r : ℝ)-1) * b r = a (r-1) + ((r : ℝ)-1) * b (r-1) ∧
    ∀ (s : ℕ) (x : ℝ), 1 ≤ s → 0 < x → x ≤ 1 → a r*x + b r*(s : ℝ) < 1 →
      ((s : ℝ) - ((s : ℝ)-1)*x) *
        (D r * ((s : ℝ) - ((r : ℝ)-1))*x + C r * ((s : ℝ)*x-1)) ≤
      x * max 0 (a (r-1)*x + b (r-1)*(s : ℝ) - 1) :=
  ⟨a_step hr, a_pos (by omega), b_pos (by omega), D_pos hr, C_pos (by omega),
    contact hr, fun _ _ hs hx one pay => scalar hr hs hx one pay⟩

end CriticalJoin.Lines
