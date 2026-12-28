module

public import Lemma040.RFForms
public import Lemma040.ALMain

@[expose] public section

namespace Heavy16.Certificate
open Finset Heavy
set_option autoImplicit false

/-- Structure at unit load. The four-sets are counted in A, regardless of their weights. -/
theorem unit_forms {A : Family} {w : Weight}
    (sub : ∀ S ∈ A, S ⊆ range 16)
    (meet : ∀ S ∈ A, ∀ T ∈ A, (S ∩ T).Nonempty)
    (wn : ∀ S ∈ A, 0 ≤ w S)
    (cap : ∀ i ∈ range 16, (∑ S ∈ A, if i ∈ S then w S else 0) ≤ 1)
    (mass : 41 ≤ 12 * (∑ S ∈ A, w S))
    (many : 7 ≤ (Global.fours A).card) :
    Forms A :=
  unit_of_suffixes AllLow.suffixes sub meet wn cap mass many

/-- The integer version applies to the original multiplicity function and
    population. Its values outside the family are unrestricted. -/
theorem weighted_forms {k N : Nat} {A : Family} {w : Mask → Nat}
    (h : Capacity16.Weighted k N A w)
    (hk : 0 < k) (mass : 41 * k ≤ 12 * N) (many : 7 ≤ (Global.fours A).card) :
    Forms A :=
  weighted_of_suffixes AllLow.suffixes h hk mass many

end Heavy16.Certificate
