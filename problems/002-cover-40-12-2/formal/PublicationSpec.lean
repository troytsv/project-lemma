import Mathlib.Data.Finset.Card
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Order.Lattice.Nat

/-! The manuscript's theorem contracts. The specification imports no proof modules. -/

namespace PublicationSpec

open Finset
open scoped BigOperators

/-- Block indices are arbitrary labels. Repeated blocks are allowed. -/
def pairCover (v k m : ℕ) : Prop :=
  ∃ B : Fin m → Finset (Fin v),
    (∀ i, (B i).card ≤ k) ∧
    (∀ x y, x ≠ y → ∃ i, x ∈ B i ∧ y ∈ B i)

/-- The usual pair covering number, using blocks of exactly size `k`. -/
noncomputable def coveringNumber (v k : ℕ) : ℕ :=
  sInf {m : ℕ | ∃ B : Fin m → Finset (Fin v),
    (∀ i, (B i).card = k) ∧
    (∀ x y, x ≠ y → ∃ i, x ∈ B i ∧ y ∈ B i)}

def noFifteen : Prop := ¬ pairCover 40 12 15

def sixteenConstruction : Prop := pairCover 40 12 16

noncomputable def exactCoveringNumber : Prop := coveringNumber 40 12 = 16

noncomputable def familyClassification : Prop :=
  ∀ n : ℕ, 0 < n → coveringNumber (10 * n) (3 * n) =
    if n = 1 then 17 else if n = 2 ∨ n = 4 then 16 else 15

noncomputable def scalesExceptFour : Prop :=
  ∀ n : ℕ, 0 < n → n ≠ 4 → coveringNumber (10 * n) (3 * n) =
    if n = 1 then 17 else if n = 2 ∨ n = 4 then 16 else 15

/-- Each block intersects the two disjoint sides in `X i` and `Y i`. -/
def crossCover (a b k m : ℕ) : Prop :=
  ∃ (X : Fin m → Finset (Fin a)) (Y : Fin m → Finset (Fin b)),
    (∀ i, (X i).card + (Y i).card ≤ k) ∧
    (∀ x y, ∃ i, x ∈ X i ∧ y ∈ Y i)

def scaledBipartite : Prop :=
  ∀ n : ℕ, 0 < n → IsLeast {m : ℕ | crossCover (16*n) (20*n) (12*n) m}
    (if 3 ∣ n then 9 else 10)

def nineBlockRigidity : Prop :=
  ∀ n : ℕ, 0 < n →
    ∀ (X : Fin 9 → Finset (Fin (16*n))) (Y : Fin 9 → Finset (Fin (20*n))),
      (∀ i, (X i).card + (Y i).card ≤ 12*n) →
      (∀ x y, ∃ i, x ∈ X i ∧ y ∈ Y i) →
      (3 ∣ n) ∧ ∀ i, 3*(X i).card = 16*n ∧ 3*(Y i).card = 20*n

def nineBlockUnique : Prop :=
  ∀ n : ℕ, 0 < n →
    ∀ (X : Fin 9 → Finset (Fin (16*n))) (Y : Fin 9 → Finset (Fin (20*n))),
      (∀ i, (X i).card + (Y i).card ≤ 12*n) →
      (∀ x y, ∃ i, x ∈ X i ∧ y ∈ Y i) →
      ∀ x y, ∃! i, x ∈ X i ∧ y ∈ Y i

abbrev Blocks := Fin 15 → Finset (Fin 40)

def pointType (B : Blocks) (x : Fin 40) : Finset (Fin 15) :=
  univ.filter (fun i => x ∈ B i)

def lowPoints (B : Blocks) : Finset (Fin 40) :=
  univ.filter (fun x => (pointType B x).card = 4)

def overlaps (B : Blocks) (x y : Fin 40) : ℕ :=
  (pointType B x ∩ pointType B y).card

def overlapBonus (B : Blocks) : ℕ :=
  ∑ x ∈ lowPoints B, ∑ y ∈ (lowPoints B).erase x,
    ((if overlaps B x y - 1 = 2 then 2 else 0) +
    (if overlaps B x y - 1 = 3 then 6 else 0))

def meanBonus : Prop :=
  ∀ {B : Blocks}, (∀ i, (B i).card ≤ 12) →
    (∀ x y, x ≠ y → ∃ i, x ∈ B i ∧ y ∈ B i) →
    2 * (lowPoints B).card < overlapBonus B

def duplicateOrFork : Prop :=
  ∀ {B : Blocks}, (∀ i, (B i).card ≤ 12) →
    (∀ x y, x ≠ y → ∃ i, x ∈ B i ∧ y ∈ B i) →
    (∃ x ∈ lowPoints B, ∃ y ∈ (lowPoints B).erase x, pointType B x = pointType B y) ∨
    ∃ x ∈ lowPoints B, ∃ y ∈ (lowPoints B).erase x, ∃ z ∈ (lowPoints B).erase x,
      y ≠ z ∧ overlaps B x y = 3 ∧ overlaps B x z = 3

noncomputable def repeatedLowTypes (B : Blocks) : Finset (Finset (Fin 15)) := by
  classical
  exact univ.powerset.filter fun pattern =>
    pattern.card = 4 ∧ ∃ x y : Fin 40, x ≠ y ∧ pointType B x = pattern ∧ pointType B y = pattern

noncomputable def atMostNineDoubles : Prop :=
  ∀ {B : Blocks}, (∀ i, (B i).card ≤ 12) →
    (∀ x y, x ≠ y → ∃ i, x ∈ B i ∧ y ∈ B i) →
    (repeatedLowTypes B).card ≤ 9

def existsSingletonLow : Prop :=
  ∀ {B : Blocks}, (∀ i, (B i).card ≤ 12) →
    (∀ x y, x ≠ y → ∃ i, x ∈ B i ∧ y ∈ B i) →
    ∃ x, (pointType B x).card = 4 ∧ ∀ y, pointType B y = pointType B x → y = x

def tripleMatching : Prop :=
  ∀ {B : Blocks}, (∀ i, (B i).card = 12) →
    (∀ x y, x ≠ y → ∃ i, x ∈ B i ∧ y ∈ B i) →
    ∀ {x y z}, (pointType B x).card = 4 → (pointType B y).card = 4 →
      (pointType B z).card = 4 → overlaps B x y = 3 → overlaps B x z = 3 →
      pointType B y = pointType B z

def doubledWitnessReduction : Prop :=
  pairCover 40 12 15 ↔ ∃ B : Blocks, (∀ i, (B i).card = 12) ∧
    (∀ x y, x ≠ y → ∃ i, x ∈ B i ∧ y ∈ B i) ∧
    ∃ x ∈ lowPoints B, ∃ y ∈ (lowPoints B).erase x, pointType B x = pointType B y

end PublicationSpec
