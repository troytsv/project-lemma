import RateWire
import Display

/-! Literal controls from the m=1, p=7 example. The two test profiles
    here make no calibration assertion at this prime. -/
open Finset LatinPhase
noncomputable section
namespace LatinOrdered.Probe

def swapEnds : Fin 3 → Fin 3 := ![2,1,0]
def labels : Fin 3 → H 1 := fun _ => 0
def bases : Finset (ZMod 7) := {6,2,4}

theorem phase_check : Function.Involutive swapEnds ∧
    (∀ a, labels (swapEnds a) = -labels a) ∧ Transversal bases := by
  refine ⟨?_, ?_, ?_⟩
  · change ∀ a, swapEnds (swapEnds a) = a
    decide
  · simp [labels]
  · constructor <;> decide

theorem primitive_one : B 1 = 1 := by decide

theorem dimensions : (rows 1 bases).card = 3 ∧ (symbols (Fin 3) bases).card = 9 := by
  rw [row_count, symbol_count, Fintype.card_fin, primitive_one]
  decide

theorem aliases_six : (∑ a, ∑ c, collision labels a c) = 6 := by
  have h : (((univ : Finset (Fin 3)) ×ˢ univ).filter
      (fun ac : Fin 3 × Fin 3 => ac.1 ≠ ac.2 ∧ labels ac.1 = labels ac.2)).card = 6 := by
    decide
  exact (LatinLaw.alias_count labels).trans (by exact_mod_cast h)

theorem alias_price : LatinLaw.aliasPrice labels = 2/9 := by
  rw [LatinLaw.aliasPrice, primitive_one, aliases_six, Fintype.card_fin]
  norm_num

theorem finite_center : LatinLaw.aliasPrice labels * (1-1/width 7) = 5/27 := by
  rw [alias_price, width]
  norm_num

def unorderedAliases : ℕ := (((univ : Finset (Fin 3)) ×ˢ univ).filter
    (fun ac : Fin 3 × Fin 3 => ac.1 < ac.2 ∧ labels ac.1 = labels ac.2)).card

theorem unordered_fails : unorderedAliases = 3 ∧
    LatinLaw.aliasPrice labels ≠
      (B 1 : ℝ) * unorderedAliases / (3 * (Fintype.card (Fin 3) : ℝ)^2) := by
  have h : unorderedAliases = 3 := by decide
  refine ⟨h, ?_⟩
  rw [alias_price, primitive_one, h, Fintype.card_fin]
  norm_num

/-- Positions of symbols, indexed by row and then symbol. -/
def position (i : Fin 3) : Fin 9 → Fin 9 :=
  if i = 0 then ![6,7,8,0,1,2,3,4,5]
  else if i = 1 then ![2,7,3,4,8,5,0,6,1]
  else ![0,6,1,2,7,3,4,8,5]

def entry (i : Fin 3) : Fin 9 → Fin 9 :=
  if i = 0 then ![3,4,5,6,7,8,0,1,2]
  else if i = 1 then ![6,8,0,2,3,5,7,1,4]
  else ![0,2,3,5,6,8,1,4,7]

theorem inverse_check : (∀ i x, entry i (position i x) = x) ∧
    (∀ i j, position i (entry i j) = j) := by decide

def layout : LatinGrid.Layout 3 9 := fun i =>
  ⟨position i, entry i, inverse_check.1 i, inverse_check.2 i⟩

/-- Fourteen times the test key. The row multipliers are 4,2,6.
    Within each base the middle symbol has class 1. -/
def key14 (i : Fin 3) (x : Fin 9) : ℕ :=
  let j : ℕ := ![4,2,6] i
  let b := if x.val < 3 then 6 else if x.val < 6 then 2 else 4
  let s := (j*b) % 7
  let d := min s (7-s)
  if i = 0 then 4*d else 2*d + if x.val % 3 = 1 then 7 else 0

theorem stable_order : ∀ (i : Fin 3) (x y : Fin 9),
    layout i x < layout i y ↔
      key14 i x < key14 i y ∨ (key14 i x = key14 i y ∧ x < y) := by decide

theorem needs_repair : layout 0 1 = layout 1 1 ∧ (0 : Fin 3) ≠ 1 := by decide

theorem raw_score : LatinGrid.raw layout = 88 := by
  have h : LatinGrid.threeN layout = 264 := by decide
  have ht := LatinGrid.three_cast layout
  rw [h] at ht
  norm_num at ht
  linarith only [ht]

/-- Both test profiles on all three rows. The second input is the
    calibration slot of the toy map, independent of tie reversal. -/
def testKey (i : Fin 3) (bit : Bool) (x : Fin 9) : ℕ :=
  let j : ℕ := ![4,2,6] i
  let b := if x.val < 3 then 6 else if x.val < 6 then 2 else 4
  let s := (j*b) % 7
  let d := min s (7-s)
  if bit then 2*d + if x.val % 3 = 1 then 7 else 0 else 4*d

def mid18 (i : Fin 3) (bit : Bool) (x : Fin 9) : ℕ :=
  let f := testKey i bit
  2*(univ.filter (fun y => f y < f x)).card + (univ.filter (fun y => f y = f x)).card

theorem row_product :
    (4:ZMod 7)*6 = 3 ∧ (4:ZMod 7)*6 ≠ 6 ∧
    (∀ i x, testKey i (decide (i ≠ 0)) x = key14 i x) := by decide

theorem pair_mids : ∀ i : Fin 3, ∀ bit : Bool,
    mid18 i bit 0 = mid18 i bit 2 ∧
    mid18 i bit 0 = (if bit then ![10,6,2] i else ![15,9,3] i) := by decide

/-- For one pair the common law costs zero while two independent draws
    at weights 1/3, 2/3 predict a nonzero distance. Units are 1/18. -/
def gapAt (i : Fin 3) (a b : Bool) :=
  (mid18 i a 0 - mid18 i b 2) + (mid18 i b 2 - mid18 i a 0)

theorem wrong_product :
    (∀ i : Fin 3, ∀ b : Bool, gapAt i b b = 0) ∧
    ((∑ i : Fin 3, (gapAt i false false + 2*gapAt i false true +
        2*gapAt i true false + 4*gapAt i true true) : ℕ) : ℚ) / (3*9*18) = 2/27 := by
  have h : ∑ i : Fin 3, (gapAt i false false + 2*gapAt i false true +
      2*gapAt i true false + 4*gapAt i true true) = 36 := by decide
  refine ⟨by decide, ?_⟩
  rw [h]
  norm_num

end LatinOrdered.Probe
end
