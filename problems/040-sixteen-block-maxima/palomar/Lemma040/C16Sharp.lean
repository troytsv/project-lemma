module

public import Lemma040.C16Distinct
public import Lemma040.IXFinal
public import Lemma040.RFResult

@[expose] public section

namespace Capacity16
set_option autoImplicit false

/-- Both results apply to the same family with its original weights. -/
theorem local_bound : LocalBound := by
  intro k v A w h k3 large many _sizes
  have forms := Heavy16.Certificate.weighted_forms h (by omega) large many
  exact IntegerExit.of_forms h k3 large forms

/-- Sixteen indexed blocks of size at most k cover all distinct pairs
    of a population of v people exactly up to this threshold. -/
theorem threshold (k v : Nat) (hk : 3 ≤ k) :
    (∃ B : Board v, Cover k B) ↔ v ≤ predicted k :=
  maximum_from_local local_bound k v hk

/-- The equivalent covering-number threshold with full, distinct blocks. -/
theorem design (k v : Nat) (hk : 3 ≤ k) (kv : k ≤ v) :
    (∃ D : Finset (Finset (Fin v)), D.card ≤ 16 ∧ (∀ S ∈ D, S.card = k) ∧
        ∀ x y : Fin v, x ≠ y → ∃ S ∈ D, x ∈ S ∧ y ∈ S) ↔ v ≤ predicted k :=
  distinct_from_local local_bound k v hk kv

end Capacity16
