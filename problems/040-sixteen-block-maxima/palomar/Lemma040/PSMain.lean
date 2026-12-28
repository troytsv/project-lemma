module

public import Lemma040.PSData

@[expose] public section

namespace Capacity16.Pencil7.Pay
set_option autoImplicit false

/-- A choice of price accompanied by actual hit and omission statements on B. -/
theorem choose {k v r : Nat} {B : Family} {u : Mask → Nat} (n : Normal k v r B u) :
    ∃ (p : Price) (hit ban : List Nat), Applies B hit ban ∧ commonTest p hit ban = true := by
  have ap : Applies B (forced r) (forbidden r) :=
    from_normal n (orientation ⟨r,n.idx⟩)
  have test : commonTest (first r) (hits r) (forbidden r) = true :=
    first_ok ⟨r,n.idx⟩
  by_cases h : r = 7
  · subst r
    rcases split n with left|right
    · exact ⟨first 7,_,_,ap.add left,test⟩
    · exact ⟨second,_,_,ap.add right,second_ok⟩
  · rw [hits, ite_eq_right h] at test
    exact ⟨first r,_,_,ap,test⟩

/-- Common prices, on the given physical family with its original integer
    multiplicities. Normalization and the smaller leaf search are separate. -/
theorem common {k v r : Nat} {B : Family} {u : Mask → Nat}
    (n : Normal k v r B u) (pos : 0 < k) :
    7*v ≤ 24*k ∧ (7*v = 24*k → 21 ∣ k) ∧ ¬ (v = 137 ∧ k = 40) := by
  obtain ⟨_,_,_,applicable,accepted⟩ := choose n
  exact consequence n pos applicable accepted

end Capacity16.Pencil7.Pay
