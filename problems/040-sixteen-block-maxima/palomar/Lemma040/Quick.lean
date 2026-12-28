module

public import Lemma040.Packed
public import Lemma040.Nibble

@[expose] public section

namespace Cov.Pack

def sums : List Nat → List Nat → Nat → Nat
  | [], _, _ => 0
  | _ :: _, [], _ => 0
  | _ :: A, 0::w, x => sums A w x
  | a :: A, (y+1)::w, x => fastCoeff a x * (y+1) + sums A w x

theorem sums_eq (A w : List Nat) (x : Nat) : sums A w x = column A w x := by
  induction A generalizing w with
  | nil => rfl
  | cons a A ih =>
    cases w with
    | nil => rfl
    | cons z w =>
      cases z with
      | zero => exact ih w
      | succ z => rw [sums, column, fastCoeff_eq, ih]

def bound (p q : Nat) (A : List Nat) (d : Nat) (w : List Nat) : Bool :=
  decide (0 < d) &&
    (decide (A.length = w.length) &&
      (decide (3*q*w.sum ≤ p*d) &&
        A.all (fun x => decide (d ≤ sums A w x))))

theorem bound_eq (p q A d w) : bound p q A d w = dual p q A d w := by
  simp only [bound, sums_eq, dual]

theorem fast {p q A B cuts images}
    (ok : audit bound p q A B cuts images = true) : Routes p q A B :=
  sound bound_eq ok

end Cov.Pack
