module

public import Lemma040.MDTest
public import Mathlib.Basic.Real.Basic

@[expose] public section

namespace Cov.MinDual
set_option autoImplicit false

private theorem zeroImage (A : List Nat) :
    (A.map (fun _ => (0 : ℝ))).sum = 0 := by
  induction A with
  | nil => rfl
  | cons _ _ ih => rw [List.map_cons, List.sum_cons, ih, add_zero]

private theorem headSum (A : List Nat) (z : Nat → ℝ) (b k : Nat) (B u : List Nat) :
    (A.map (fun y => (column (b :: B) (k :: u) y : ℝ) * z y)).sum =
      (k : ℝ) * (A.map (fun y => (coeff b y : ℝ) * z y)).sum +
      (A.map (fun y => (column B u y : ℝ) * z y)).sum := by
  induction A with
  | nil => simp only [List.map_nil, List.sum_nil, mul_zero, add_zero]
  | cons y A ih =>
    simp only [List.map_cons, List.sum_cons]
    rw [ih, column_cons, Nat.cast_add, Nat.cast_mul, add_mul,
        mul_comm (coeff b y : ℝ) (k : ℝ), mul_assoc, mul_add, add_add_add_comm]

/-- Surplus multipliers still count against the budget. Unmatched rows
    contribute zero. No sign condition on the column weights is needed. -/
theorem upper (A : List Nat) (z : Nat → ℝ) (B u : List Nat)
    (rows : ∀ a ∈ B, (A.map (fun y => (coeff a y : ℝ) * z y)).sum ≤ 21) :
    (A.map (fun y => (column B u y : ℝ) * z y)).sum ≤ 21 * (u.sum : ℝ) := by
  induction B generalizing u with
  | nil =>
    simp only [column, Nat.cast_zero, zero_mul, zeroImage]
    have h : (0 : ℝ) ≤ ((21 : Nat) : ℝ) := Nat.cast_nonneg _
    rw [Nat.cast_ofNat] at h
    exact mul_nonneg h (Nat.cast_nonneg _)
  | cons b B ih =>
    cases u with
    | nil =>
      simp only [column, Nat.cast_zero, zero_mul, zeroImage, List.sum_nil, mul_zero, le_refl]
    | cons k u =>
      rw [headSum, List.sum_cons, Nat.cast_add, mul_add, mul_comm (21 : ℝ) (k : ℝ)]
      exact add_le_add
        (mul_le_mul_of_nonneg_left (rows b (.head _)) (Nat.cast_nonneg k))
        (ih u (fun a ha => rows a (.tail b ha)))

end Cov.MinDual
