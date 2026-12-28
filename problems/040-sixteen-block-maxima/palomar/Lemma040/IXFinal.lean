module

public import Lemma040.IXResult
public import Lemma040.IXEight
public import Lemma040.TriReady

@[expose] public section

namespace Capacity16.IntegerExit
set_option autoImplicit false

/-- The final weighting and the classified family are the same. Both case
    inputs of answer are now supplied, with no additional support premise. -/
theorem of_forms {k v : Nat} {A : Finset (Finset Nat)} {w : Finset Nat → Nat}
    (h : Weighted k v A w) (k3 : 3 ≤ k) (large : 41*k ≤ 12*v)
    (forms : Heavy16.Certificate.Forms A) :
    (24*k ≤ 7*v →
      let a := (4*k-v)/3
      5*v ≤ 15*k+12*a ∨ 4*v ≤ 13*k+4*a ∨ (7*v = 24*k ∧ 21 ∣ k)) ∧
    ¬ (k = 19 ∧ v = 65 ∨ k = 24 ∧ v = 82 ∨ k = 40 ∧ v = 137) :=
  answer price_eight (@Pencil7.triangle_ready) h k3 large forms

end Capacity16.IntegerExit
