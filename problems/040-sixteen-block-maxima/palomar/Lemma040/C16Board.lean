module

public import Mathlib.Data.Finset.Card

@[expose] public section

namespace Capacity16
set_option autoImplicit false

/-- Sixteen indexed blocks on v distinct point IDs. -/
abbrev Board (v : Nat) := Fin 16 → Finset (Fin v)

/-- Each block has at most k points and every distinct pair occurs together. -/
def Cover {v : Nat} (k : Nat) (B : Board v) : Prop :=
  (∀ j, (B j).card ≤ k) ∧ ∀ x y, x ≠ y → ∃ j, x ∈ B j ∧ y ∈ B j

/-- Target population. The 44-point construction is specific to capacity 13. -/
def predicted (k : Nat) : Nat :=
  if k = 13 then 44
  else 31*k/9 - (if k%27 ∈ [3,7,8,9,12,13,14,18,19,23,24,25] then 1 else 0)

end Capacity16
