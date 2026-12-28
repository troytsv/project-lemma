module

public import Lemma040.C16Entry

@[expose] public section

namespace Capacity16
set_option autoImplicit false

/-- The only remaining local input. All conditions refer to the original
    support. There is no requirement on weights away from the support. -/
def LocalBound : Prop :=
  ∀ {k v : Nat} {A : Finset (Finset Nat)} {w : Finset Nat → Nat},
    Weighted k v A w → 3 ≤ k → 41*k ≤ 12*v →
    7 ≤ (Weighted.fours A).card → (∀ S ∈ A, 4 ≤ S.card) →
    (24*k ≤ 7*v →
      let a := (4*k-v)/3
      5*v ≤ 15*k+12*a ∨ 4*v ≤ 13*k+4*a ∨ (7*v = 24*k ∧ 21 ∣ k)) ∧
    ¬ (k = 19 ∧ v = 65 ∨ k = 24 ∧ v = 82 ∨ k = 40 ∧ v = 137)

end Capacity16
