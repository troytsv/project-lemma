import PublicationSpec
import Mathlib.Data.Finset.Prod

/-! Independent statements for the original weighted proof. -/

namespace PublicationSpec
open Finset

noncomputable def fullAtMostOneDouble : Prop :=
  ∀ {B : Blocks}, (∀ i, (B i).card = 12) →
    (∀ x y, x ≠ y → ∃ i, x ∈ B i ∧ y ∈ B i) → (repeatedLowTypes B).card ≤ 1

/-- Physical points with the same membership row still count individually.
The increasing order counts each unordered pair once. -/
def physicalTriplePairs (B : Blocks) : Finset (Fin 40 × Fin 40) :=
  (lowPoints B ×ˢ lowPoints B).filter (fun p => p.1 < p.2 ∧ overlaps B p.1 p.2 = 3)

noncomputable def originalFrameBounds : Prop :=
  ∀ {B : Blocks}, (∀ i, (B i).card = 12) →
    (∀ x y, x ≠ y → ∃ i, x ∈ B i ∧ y ∈ B i) →
    (repeatedLowTypes B).card ≤ 1 ∧ (physicalTriplePairs B).card ≤ 6 ∧
    20 ≤ (lowPoints B).card ∧ (lowPoints B).card ≤ 23 ∧ overlapBonus B ≤ 36

end PublicationSpec
