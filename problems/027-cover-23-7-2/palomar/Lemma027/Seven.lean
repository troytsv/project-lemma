module

public import Mathlib.Data.Finset.Card

@[expose] public section

namespace SmallSeven

/-- Blocks are indexed. Empty blocks and repeated entries of the family are allowed. -/
def Covers (v b : ℕ) (B : Fin b → Finset (Fin v)) : Prop :=
  (∀ i, (B i).card ≤ 7) ∧ ∀ x y, x ≠ y → ∃ i, x ∈ B i ∧ y ∈ B i

def Possible (v b : ℕ) : Prop := ∃ B : Fin b → Finset (Fin v), Covers v b B

end SmallSeven
