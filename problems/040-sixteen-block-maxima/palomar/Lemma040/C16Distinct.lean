module

public import Lemma040.C16Full
public import Lemma040.C16Exit

@[expose] public section

namespace Capacity16
set_option autoImplicit false

/-- The lower implication for full blocks uses no geometric input. -/
theorem full_attain (k v : Nat) (hk : 3 ≤ k) (kv : k ≤ v) (hv : v ≤ predicted k) :
    ∃ D : Finset (Finset (Fin v)), D.card ≤ 16 ∧ (∀ S ∈ D, S.card = k) ∧
        ∀ x y : Fin v, x ≠ y → ∃ S ∈ D, x ∈ S ∧ y ∈ S :=
  (full_iff k v hk kv).mp (attain k v hk hv)

/-- Ordinary covering designs use at most sixteen different k-sets. -/
theorem distinct_from_local (step : LocalBound) (k v : Nat) (hk : 3 ≤ k) (kv : k ≤ v) :
    (∃ D : Finset (Finset (Fin v)), D.card ≤ 16 ∧ (∀ S ∈ D, S.card = k) ∧
        ∀ x y : Fin v, x ≠ y → ∃ S ∈ D, x ∈ S ∧ y ∈ S) ↔ v ≤ predicted k :=
  (full_iff k v hk kv).symm.trans (maximum_from_local step k v hk)

end Capacity16
