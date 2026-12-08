module

public import Mathlib.Tactic

@[expose] public section

namespace PetersenGap.Character

/-- A jump lies in the closed middle third modulo n. -/
def Separated (n a : ℤ) : Prop :=
  ∃ t : ℤ, n ≤ 3 * (a - t*n) ∧ 3 * (a - t*n) ≤ 2*n

def Outer (n k : ℕ) : Prop :=
  ∃ q : ℤ, Separated n q ∧ Separated n (k*q) ∧ Separated n (3*(k:ℤ)*q)

def Inner (n k : ℕ) : Prop :=
  ∃ q : ℤ, Separated n q ∧ Separated n (k*q) ∧ Separated n (3*q)

end PetersenGap.Character
