module

public import Lemma040.MDZip
public import Lemma040.MDUpper

@[expose] public section

namespace Cov.MinDual
set_option autoImplicit false

/-- Sum the nonnegative products (f a - d) * (z a - x) over the list.
    The statement keeps the terms on opposite sides to avoid any
    subtraction in the certificate arithmetic. -/
private theorem lower (A : List Nat) (f : Nat → Nat) (z : Nat → ℝ) (x : ℝ) (d : Nat)
    (floor : ∀ a ∈ A, x ≤ z a) (paid : ∀ a ∈ A, d ≤ f a) :
    (d : ℝ) * (A.map z).sum + ((A.map f).sum : ℝ) * x ≤
    (A.map (fun a => (f a : ℝ) * z a)).sum + ((d * A.length : Nat) : ℝ) * x := by
  induction A with
  | nil => simp
  | cons a A ih =>
    have h : (d : ℝ) ≤ (f a : ℝ) := Nat.cast_le.mpr (paid a (.head _))
    have pair := mul_le_mul_of_nonneg_right h (sub_nonneg.mpr (floor a (.head _)))
    rw [mul_sub, mul_sub, le_sub_iff_add_le, sub_add_eq_add_sub, sub_le_iff_le_add] at pair
    have tail := ih (fun b hb => floor b (.tail _ hb)) (fun b hb => paid b (.tail _ hb))
    have both := add_le_add pair tail
    rw [add_add_add_comm, add_add_add_comm ((f a : ℝ) * z a), add_comm ((d : ℝ) * x)] at both
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    rw [Nat.mul_succ]
    simp only [Nat.cast_add, add_mul, mul_add]
    exact both

/-- The common lower bound pays for all p slots, not just the ones shown.
    The actual minimum need not occur in this prefix. -/
theorem weighted {p h : Nat} {A : List Nat} {d : Nat} {u : List Nat}
    (bill : Matrix p h A d u) (z : Nat → ℝ) (x : ℝ)
    (len : A.length ≤ p) (nonneg : 0 ≤ x) (floor : ∀ a ∈ A, x ≤ z a)
    (rows : ∀ a ∈ A, (A.map (fun b => (coeff a b : ℝ) * z b)).sum ≤ 21) :
    (d : ℝ) * ((A.map z).sum + ((p - A.length : Nat) : ℝ) * x) ≤ 21 * (u.sum : ℝ) := by
  obtain ⟨_,_,_,per,total⟩ := (cert_iff p h A d u).mpr bill
  have t : ((p * d : Nat) : ℝ) ≤ ((A.map (column A u)).sum : ℝ) := Nat.cast_le.mpr total
  have e : p * d = d * (p - A.length) + d * A.length := by
    rw [← Nat.left_distrib, Nat.sub_add_cancel len, Nat.mul_comm]
  have combined := (add_le_add le_rfl (mul_le_mul_of_nonneg_right t nonneg)).trans
    (lower A (column A u) z x d floor per)
  rw [e, Nat.cast_add, add_mul, ← add_assoc, Nat.cast_mul, mul_assoc, ← mul_add] at combined
  exact (le_of_add_le_add_right combined).trans (upper A z A u rows)

theorem reject {p h : Nat} {A : List Nat} {d : Nat} {u : List Nat}
    (bill : Matrix p h A d u) (z : Nat → ℝ) (x : ℝ)
    (len : A.length ≤ p) (nonneg : 0 ≤ x) (floor : ∀ a ∈ A, x ≤ z a)
    (rows : ∀ a ∈ A, (A.map (fun b => (coeff a b : ℝ) * z b)).sum ≤ 21) :
    40 * ((A.map z).sum + ((p - A.length : Nat) : ℝ) * x) < (h : ℝ) := by
  have bound := weighted bill z x len nonneg floor rows
  have pay : ((840 * u.sum : Nat) : ℝ) < ((h * d : Nat) : ℝ) := Nat.cast_lt.mpr bill.2.2.1
  have pos : (0 : ℝ) ≤ ((40 : Nat) : ℝ) := Nat.cast_nonneg _
  rw [Nat.cast_ofNat] at pos
  apply lt_of_mul_lt_mul_right _ (Nat.cast_nonneg d : (0 : ℝ) ≤ (d : ℝ))
  rw [mul_assoc, mul_comm _ (d : ℝ)]
  apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left bound pos)
  rw [show 840 * u.sum = 40 * (21 * u.sum) by omega,
      Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_ofNat] at pay
  exact pay

end Cov.MinDual
