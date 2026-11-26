import Mathlib.Data.Finset.Card
import Mathlib.Data.Fin.VecNotation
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

/-- Anchor incidence masks in the order of the four canonical residual graphs. -/
def residualMask (c : Fin 4) (w : Fin 38) : ℕ :=
  let x := w.val
  match c.val with
  | 0 => if x = 0 then 7 else if x < 10 then 1 else if x < 19 then 2 else if x < 28 then 4 else 8
  | 1 => if x < 2 then 3 else if x < 10 then 1 else if x < 18 then 2 else if x < 28 then 4 else 8
  | 2 => if x = 0 then 3 else if x = 1 then 5 else if x < 10 then 1 else if x < 19 then 2 else if x < 28 then 4 else 8
  | _ => if x = 0 then 3 else if x = 1 then 12 else if x < 11 then 1 else if x < 20 then 2 else if x < 29 then 4 else 8

def fourLayoutReduction : Prop :=
  pairCover 40 12 15 ↔ ∃ c : Fin 4, ∃ D : Fin 11 → Finset (Fin 38),
    (∀ i, (D i).card ≤ 12) ∧ ∀ x y, x ≠ y → (residualMask c x &&& residualMask c y) = 0 →
      ∃ i, x ∈ D i ∧ y ∈ D i

def tenGroupHigh : Prop :=
  ∀ {D : Fin 11 → Finset (Fin 38)} {G : Finset (Fin 38)},
    (∀ i, (D i).card ≤ 12) → G.card = 10 →
    (∀ x ∈ G, ∀ y ∉ G, ∃ i, x ∈ D i ∧ y ∈ D i) →
    4 ≤ (G.filter fun x => 4 ≤ (univ.filter fun i => x ∈ D i).card).card

def residualCover (c : Fin 4) (b : ℕ) : Prop :=
  ∃ D : Fin b → Finset (Fin 38), (∀ i, (D i).card ≤ 12) ∧
    ∀ x y, x ≠ y → (residualMask c x &&& residualMask c y) = 0 → ∃ i, x ∈ D i ∧ y ∈ D i

def fourResidualBounds : Prop :=
  ∀ c, residualCover c 12 ∧ ∀ b, residualCover c b → 11 ≤ b

noncomputable def oneDoubleHighTriple : Prop :=
  ∀ {B : Blocks}, (∀ i, (B i).card = 12) →
    (∀ x y, x ≠ y → ∃ i, x ∈ B i ∧ y ∈ B i) →
    (repeatedLowTypes B).card = 1 →
    (lowPoints B).card = 20 ∧ ∃ x ∈ univ.filter (fun y => (pointType B y).card = 5),
      3 ≤ ((univ.filter (fun y => (pointType B y).card = 5)).filter
        (fun y => pointType B y = pointType B x)).card

def twentyBonusGt52 : Prop :=
  ∀ {B : Blocks}, (∀ i, (B i).card = 12) →
    (∀ x y, x ≠ y → ∃ i, x ∈ B i ∧ y ∈ B i) →
    (lowPoints B).card = 20 → 52 < overlapBonus B

noncomputable def twoDoubledTypes : Prop :=
  ∀ {B : Blocks}, (∀ i, (B i).card = 12) →
    (∀ x y, x ≠ y → ∃ i, x ∈ B i ∧ y ∈ B i) → 2 ≤ (repeatedLowTypes B).card

noncomputable def atMostSixDoubles : Prop :=
  ∀ {B : Blocks}, (∀ i, (B i).card ≤ 12) →
    (∀ x y, x ≠ y → ∃ i, x ∈ B i ∧ y ∈ B i) →
    (repeatedLowTypes B).card ≤ 6

noncomputable def fullAtMostFiveDoubles : Prop :=
  ∀ {B : Blocks}, (∀ i, (B i).card = 12) →
    (∀ x y, x ≠ y → ∃ i, x ∈ B i ∧ y ∈ B i) →
    (repeatedLowTypes B).card ≤ 5

noncomputable def fullAtMostFourDoubles : Prop :=
  ∀ {B : Blocks}, (∀ i, (B i).card = 12) →
    (∀ x y, x ≠ y → ∃ i, x ∈ B i ∧ y ∈ B i) →
    (repeatedLowTypes B).card ≤ 4

noncomputable def atMostFourDoubles : Prop :=
  ∀ {B : Blocks}, (∀ i, (B i).card ≤ 12) →
    (∀ x y, x ≠ y → ∃ i, x ∈ B i ∧ y ∈ B i) →
    (repeatedLowTypes B).card ≤ 4

noncomputable def atMostSevenDoubles : Prop :=
  ∀ {B : Blocks}, (∀ i, (B i).card ≤ 12) →
    (∀ x y, x ≠ y → ∃ i, x ∈ B i ∧ y ∈ B i) →
    (repeatedLowTypes B).card ≤ 7

noncomputable def atMostEightDoubles : Prop :=
  ∀ {B : Blocks}, (∀ i, (B i).card ≤ 12) →
    (∀ x y, x ≠ y → ∃ i, x ∈ B i ∧ y ∈ B i) →
    (repeatedLowTypes B).card ≤ 8

def fiveRowLayouts : List (Fin 5 → Nat) :=
  [![15,113,897,1170,7169], ![15,1170,113,897,7169],
   ![170,212,263,537,1121], ![170,263,212,537,1121], ![263,537,170,212,1121],
   ![195,269,534,1066,2097], ![269,534,195,1066,2097], ![269,2097,195,534,1066]]

def fixedRow : Fin 7 → Fin 5 := ![0,1,2,3,4,0,1]

def fourMarkedLayouts : List (Fin 5 → Nat) :=
  [![113,897,1170,7169,15], ![15,113,897,7169,1170], ![212,263,537,1121,170],
   ![170,212,537,1121,263], ![269,534,1066,2097,195], ![195,534,1066,2097,269]]

noncomputable def coverCasesFrom (mixedLayouts : ℕ → List (Fin 5 → Nat))
    (fourLayouts : List (Fin 5 → Nat)) : Prop :=
  ∀ {B : Blocks}, (∀ i, (B i).card = 12) →
    (∀ x y, x ≠ y → ∃ i, x ∈ B i ∧ y ∈ B i) →
    let d := (repeatedLowTypes B).card
    d ∈ ([2,3,4] : List ℕ) ∧
    ∃ R ∈ (if d = 4 then fourLayouts else mixedLayouts d),
      ∃ τ : Equiv.Perm (Fin 15), ∃ p : Fin 5 ↪ Fin 40,
        (∀ j, (pointType B (p j)).map τ.toEmbedding =
          univ.filter (fun i : Fin 15 => (R j).testBit i.val)) ∧
        ∀ j, pointType B (p j) ∈ repeatedLowTypes B ↔
          (if d = 2 then j.val < 2 else if d = 3 then 2 ≤ j.val else j ≠ 4)

noncomputable def coverCasesWith := coverCasesFrom (fun _ => fiveRowLayouts)

noncomputable def markedCoverCases : Prop := coverCasesWith fourMarkedLayouts

def fiveNonpencilLayouts : List (Fin 5 → Nat) :=
  [![113,897,1170,7169,15], ![212,263,537,1121,170], ![170,212,537,1121,263],
   ![269,534,1066,2097,195], ![195,534,1066,2097,269]]

noncomputable def markedWithoutPencil : Prop := coverCasesWith fiveNonpencilLayouts

noncomputable def nineteenMarkedLayouts : Prop :=
  coverCasesFrom (fun d => fiveRowLayouts.erase (if d = 2 then ![15,113,897,1170,7169]
    else ![15,1170,113,897,7169])) fiveNonpencilLayouts

/-- Four four-block rows through the common block, pairwise disjoint away from it.
Coordinates are normalized to the four triples 1..3, 4..6, 7..9 and 10..12. -/
noncomputable def exteriorRepeatedType : Prop :=
  ∀ {B : Blocks}, (∀ i, (B i).card = 12) →
    (∀ x y, x ≠ y → ∃ i, x ∈ B i ∧ y ∈ B i) →
    (∀ j : Fin 4, ∃ x, pointType B x = univ.filter (fun i : Fin 15 =>
      (![15,113,897,7169] j : Nat).testBit i.val)) →
    let S := univ.filter (fun x => x ∉ B 0 ∧ (pointType B x).card = 4)
    (S.image (pointType B)).card ≤ 8 ∧
      ∃ x ∈ S, ∃ y ∈ S, x ≠ y ∧ pointType B x = pointType B y

noncomputable def threeThroughBlock : Prop :=
  ∀ {B : Blocks}, (∀ i, (B i).card ≤ 12) →
    (∀ x y, x ≠ y → ∃ i, x ∈ B i ∧ y ∈ B i) →
    ∀ i : Fin 15, ((repeatedLowTypes B).filter (fun t => i ∈ t)).card ≤ 3

def eightResidualDesigns : Prop :=
  pairCover 40 12 15 ↔ ∃ R ∈ fiveRowLayouts, ∃ D : Fin 15 → Finset (Fin 33),
    (∀ i, (D i).card + (univ.filter fun a : Fin 7 => (R (fixedRow a)).testBit i.val).card ≤ 12) ∧
    (∀ x y, x ≠ y → ∃ i, x ∈ D i ∧ y ∈ D i) ∧
    ∀ (w : Fin 33) (j : Fin 5), ∃ i : Fin 15, (R j).testBit i.val ∧ w ∈ D i

/-- Both copies of all five repeated types occur in one of these two layouts
after a single permutation of the original fifteen blocks. -/
noncomputable def exactFiveSurvivors : Prop :=
  ∀ {B : Blocks}, (∀ i, (B i).card = 12) →
    (∀ x y, x ≠ y → ∃ i, x ∈ B i ∧ y ∈ B i) → (repeatedLowTypes B).card = 5 →
    ∃ R ∈ ([![170,212,263,537,1121], ![195,269,534,1066,2097]] : List (Fin 5 → ℕ)),
      ∃ τ : Equiv.Perm (Fin 15), ∃ slots : Fin 5 × Bool ↪ Fin 40, ∀ j c,
        pointType (fun i => B (τ.symm i)) (slots (j,c)) = univ.filter (fun i : Fin 15 => (R j).testBit i.val)

noncomputable def sixteenMarkedLayouts : Prop :=
  coverCasesFrom (fun _ => fiveRowLayouts.drop 2) (fourMarkedLayouts.drop 2)

def lastTwoFiveRows : List (Fin 5 → Nat) :=
  [![170,212,263,537,1121], ![195,269,534,1066,2097]]

noncomputable def twoCoreFeasibility : Prop :=
  pairCover 40 12 15 ↔ ∃ R ∈ lastTwoFiveRows, ∃ B : Blocks,
    (∀ i, (B i).card = 12) ∧ (∀ x y, x ≠ y → ∃ i, x ∈ B i ∧ y ∈ B i) ∧
    ∃ p : Fin 5 ↪ Fin 40, ∀ j, pointType B (p j) =
      univ.filter (fun i : Fin 15 => (R j).testBit i.val)

noncomputable def excludesSingleTransverse : Prop :=
  let mask := fun (m : ℕ) => univ.filter (fun i : Fin 15 => m.testBit i.val)
  ∀ {B : Blocks}, (∀ i, (B i).card = 12) →
    (∀ x y, x ≠ y → ∃ i, x ∈ B i ∧ y ∈ B i) →
    (∀ j : Fin 4, ∃ x, pointType B x = mask (![15,113,897,7169] j)) →
    mask 1170 ∈ repeatedLowTypes B →
    (∀ T ∈ repeatedLowTypes B, T = mask 1170 ∨
      ∃ j : Fin 4, T = mask (![15,113,897,7169] j)) → False

abbrev LowRow := Finset (Fin 15)

def sampleLoad (M : Multiset LowRow) (i : Fin 15) :=
  (M.filter (fun T => i ∈ T)).card

/-- A finite necessary condition. The multiset counts actual points with their multiplicities. -/
def sampleConditions (d : ℕ) (R : Fin 5 → ℕ) (M : Multiset LowRow) : Prop :=
  let decode := fun (m : ℕ) => univ.filter (fun i : Fin 15 => m.testBit i.val)
  M.card = 20 ∧
    ((∀ T ∈ M.toFinset, (M.map (fun U => (T ∩ U).card - 1)).sum ≤ 8) ∧
     (∀ T ∈ M.toFinset, ∀ U ∈ M.toFinset, (T ∩ U).Nonempty) ∧
     (∀ R ∈ M.toFinset, ∀ S ∈ M.toFinset, ∀ T ∈ M.toFinset,
       (R ∩ S).card = 3 → (R ∩ T).card = 3 → S = T) ∧
     (∀ i, sampleLoad M i ≤ 12)) ∧
    (∀ X ∈ M.toFinset, ∀ Y ∈ M.toFinset, ∀ a ∈ X, ∀ b ∈ Y, a ≠ b →
      X.erase a = Y.erase b → (X.erase a).card = 3 →
      (∀ T ∈ M.toFinset, a ∈ T → b ∉ T) ∧
      sampleLoad M a + 2 * (M.filter (fun T => X.erase a ⊆ T)).card ≤ 8 ∧
      sampleLoad M b + 2 * (M.filter (fun T => X.erase a ⊆ T)).card ≤ 8) ∧
    (∀ T ∈ M.toFinset, T.card = 4) ∧
    (∀ j : Fin 5, M.count (decode (R j)) =
      if (if d = 2 then j.val < 2 else if d = 3 then 2 ≤ j.val else j ≠ 4) then 2 else 1) ∧
    ∀ T ∈ M.toFinset, (∀ j, T ≠ decode (R j)) → M.count T = 1

def twentyLowSelection : Prop :=
  pairCover 40 12 15 → ∃ d ∈ ([2,3,4] : List ℕ),
    ∃ R ∈ (if d = 4 then fourMarkedLayouts.drop 2 else fiveRowLayouts.drop 2),
    ∃ M, sampleConditions d R M

def firstFourForbidden : Prop :=
  ∀ M, sampleConditions 4 ![212,263,537,1121,170] M →
    ∀ m ∈ ([46,58,106,172,178,180,202,204,210,387,424,464,649,674,708,1162,
      1172,1185,338,588,1076] : List ℕ),
       univ.filter (fun i : Fin 15 => m.testBit i.val) ∉ M.toFinset

/-- The first four-double marking permits no physical twenty-low sample. -/
def firstMarkedSampleImpossible : Prop :=
  ∀ M, ¬ sampleConditions 4 ![212,263,537,1121,170] M

/-- Target-size samples after removing the first four-double marking. -/
def fifteenSampleLayouts : Prop :=
  pairCover 40 12 15 → ∃ d ∈ ([2,3,4] : List ℕ),
    ∃ R ∈ (if d = 4 then fourMarkedLayouts.drop 3 else fiveRowLayouts.drop 2),
    ∃ M, sampleConditions d R M

end PublicationSpec
