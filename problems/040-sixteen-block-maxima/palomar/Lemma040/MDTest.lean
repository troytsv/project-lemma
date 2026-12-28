module

public import Lemma040.Cone

@[expose] public section

/- The certificate stores d first, then the multipliers in the same order
as the masks. At a transition the new mask occupies the first position. -/
namespace Cov.MinDual
open Cov.Pack
set_option autoImplicit false

def Cert (p h : Nat) (A : List Nat) (d : Nat) (u : List Nat) : Prop :=
  0 < d ∧ A.length = u.length ∧ 840 * u.sum < h * d ∧
    (∀ a ∈ A, d ≤ column A u a) ∧ p * d ≤ (A.map (column A u)).sum

/-- Short-circuit if a column is too small. Exhausting the budget early
    does not exempt any of the remaining columns from its own check. -/
def funds (f : Nat → Nat) (d : Nat) : List Nat → Nat → Bool
  | [], left => left == 0
  | a :: A, left =>
    let v := f a
    decide (d ≤ v) && funds f d A (left - v)

def test (p h : Nat) (A : List Nat) (d : Nat) (u : List Nat) : Bool :=
  decide (0 < d) && (decide (A.length = u.length) &&
    (decide (840 * u.sum < h * d) && funds (sums A u) d A (p * d)))

/-- The representative is allowed to have a smaller diagonal than the
    actual four-set. Validity of the actual addition is checked separately. -/
def cut (p h : Nat) (A : List Nat) (word : Nat) : Bool :=
  decide (fastCoeff (low word) (low word) ≤ 3) &&
    test p h (low word :: A) (denom word) (ys A word)

theorem funds_iff (f : Nat → Nat) (d : Nat) (A : List Nat) (left : Nat) :
    funds f d A left = true ↔ (∀ a ∈ A, d ≤ f a) ∧ left ≤ (A.map f).sum := by
  induction A generalizing left with
  | nil => simp [funds]
  | cons a A ih =>
    simp only [funds, Bool.and_eq_true_iff, decide_eq_true_eq, ih, List.map_cons, List.sum_cons]
    constructor
    · rintro ⟨hd,hA,s⟩
      refine ⟨?_,by omega⟩
      intro b hb
      rcases List.mem_cons.mp hb with rfl | hb
      · exact hd
      exact hA b hb
    · rintro ⟨h,s⟩
      exact ⟨h a (.head _),fun b hb => h b (.tail _ hb),by omega⟩

theorem test_iff (p h : Nat) (A : List Nat) (d : Nat) (u : List Nat) :
    test p h A d u = true ↔ Cert p h A d u := by
  have eq : sums A u = column A u := funext (sums_eq A u)
  simp only [test, Bool.and_eq_true_iff, decide_eq_true_eq, eq, funds_iff, Cert]

theorem cut_iff (p h : Nat) (A : List Nat) (word : Nat) :
    cut p h A word = true ↔ coeff (low word) (low word) ≤ 3 ∧
      Cert p h (low word :: A) (denom word) (ys A word) := by
  simp only [cut, Bool.and_eq_true_iff, decide_eq_true_eq, fastCoeff_eq, test_iff]

end Cov.MinDual
