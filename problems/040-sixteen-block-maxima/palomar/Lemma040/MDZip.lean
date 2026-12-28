module

public import Lemma040.MDTest

@[expose] public section

namespace Cov.MinDual
set_option autoImplicit false

/-- Literal dot product, including zeros and the diagonal. -/
def price (A u : List Nat) (a : Nat) : Nat :=
  ((A.zip u).map (fun e => coeff e.1 a * e.2)).sum

theorem column_eq (A u : List Nat) (a : Nat) : column A u a = price A u a := by
  unfold price
  induction A generalizing u with
  | nil => rfl
  | cons b A ih =>
    cases u with
    | nil => rfl
    | cons k u =>
      rw [column_cons,ih]
      rfl

def Matrix (p h : Nat) (A : List Nat) (d : Nat) (u : List Nat) : Prop :=
  0 < d ∧ A.length = u.length ∧ 840 * u.sum < h * d ∧
    (∀ a ∈ A, d ≤ price A u a) ∧ p * d ≤ (A.map (price A u)).sum

theorem cert_iff (p h : Nat) (A : List Nat) (d : Nat) (u : List Nat) :
    Cert p h A d u ↔ Matrix p h A d u := by
  have eq : column A u = price A u := funext (column_eq A u)
  rw [Cert, Matrix, eq]

theorem test_matrix (p h : Nat) (A : List Nat) (d : Nat) (u : List Nat) :
    test p h A d u = true ↔ Matrix p h A d u :=
  (test_iff p h A d u).trans (cert_iff p h A d u)

end Cov.MinDual
