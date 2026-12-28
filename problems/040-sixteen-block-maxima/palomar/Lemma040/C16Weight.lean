module

public import Mathlib.Data.Finset.Card
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

@[expose] public section

namespace Capacity16
set_option autoImplicit false

/-- Distinct incidence sets, with the number of point IDs of each kind.
    The intersection condition includes the diagonal. Values of w outside
    A are unrestricted and do not enter any sum. -/
structure Weighted (k v : Nat) (A : Finset (Finset Nat)) (w : Finset Nat → Nat) : Prop where
  sub : ∀ S ∈ A, S ⊆ Finset.range 16
  meet : ∀ S ∈ A, ∀ T ∈ A, (S ∩ T).Nonempty
  pos : ∀ S ∈ A, 0 < w S
  total : (∑ S ∈ A, w S) = v
  cap : ∀ i ∈ Finset.range 16, (∑ S ∈ A, if i ∈ S then w S else 0) ≤ k

end Capacity16
