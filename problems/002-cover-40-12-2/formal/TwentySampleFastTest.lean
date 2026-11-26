import TwentySampleFastRank
import TwentySampleColorTransfer

namespace CoverForty.TwentySample
open Incidence GradedPrice

def fastCharge (rows : List ℕ) (a : ℕ) : ℕ :=
  (rows.map (fun b => fastRank (a &&& b) - 1)).sum

private def fastPrefix (rows : List ℕ) : Bool :=
  (rows.all (fun a => rows.all (fun b => (a &&& b) != 0) &&
    decide (fastCharge rows a ≤ 8))) &&
  (List.finRange 15).all (fun i => decide (numericLoad rows i ≤ 12))

private def differingColumn (r s : ℕ) : Option Block :=
  (List.finRange 15).find? (fun i => r.testBit i.val && !s.testBit i.val)

private def fastColumns (rows : List ℕ) (r s : ℕ) : Bool :=
  if fastRank r == 4 && fastRank s == 4 then
    match differingColumn r s, differingColumn s r with
    | some a, some b =>
      let twice := 2 * (rows.filter (fun t => (r &&& s) &&& t == r &&& s)).length
      decide (numericLoad rows a + twice ≤ 8) &&
        decide (numericLoad rows b + twice ≤ 8) &&
        rows.all (fun t => !(t.testBit a.val && t.testBit b.val))
    | _, _ => true
  else true

def fastTripleAt (rows types : List ℕ) (r : ℕ) : Bool :=
  match types.filter (fun s => fastRank (r &&& s) == 3) with
  | [] => true
  | s :: others => others.all (· == s) && fastColumns rows r s

private def fastTriple (rows : List ℕ) : Bool :=
  let types := rows.eraseDups
  types.all (fun r => fastTripleAt rows types r)

/-- The existing row test with the packed rank computation and an earlier
disjointness check. -/
def fastRowTest (rows : List ℕ) : Bool := fastPrefix rows && fastTriple rows

private theorem fastPrefix_eq (rows : List ℕ) : fastPrefix rows = numericPrefixCheck rows := by
  have charge (a : ℕ) : fastCharge rows a = numericCharge rows a := by
    simp only [fastCharge,numericCharge,fastRank_eq]
    rfl
  simp only [fastPrefix,numericPrefixCheck,charge]
  congr 2
  funext a
  exact Bool.and_comm _ _

private theorem fastTriple_eq (rows : List ℕ) : fastTriple rows = numericTripleCheck rows := by
  simp only [fastTriple,fastTripleAt,numericTripleCheck,fastColumns,fastRank_eq]
  rfl

theorem fastRowTest_eq (rows : List ℕ) : fastRowTest rows = rowTest rows := by
  simp only [fastRowTest,rowTest,fastPrefix_eq,fastTriple_eq]

theorem fastRowTest_eq_rowTest : fastRowTest = rowTest := funext fastRowTest_eq

example : fastRowTest [15,15,23] = true := by decide +kernel
example : fastRowTest [15,23,39] = false := by decide +kernel
example : fastRowTest [15,23,57] = false := by decide +kernel
example : fastRowTest [15,15,23,23] = false := by decide +kernel
example : fastRowTest [15,240] = false := by decide +kernel

#print axioms fastRowTest_eq_rowTest

/-- One byte selects the failed check and the position of a row or column.
The search may propose any byte. An accepted rejection always has a mathematical reason. -/
def rejectAt (rows : List Nat) (hint : Nat) : Bool :=
  let i := hint / 4
  match hint % 4 with
  | 0 => match rows[i]? with
    | some r => !(rows.all (fun s => (r &&& s) != 0))
    | none => false
  | 1 => match rows[i]? with
    | some r => decide (8 < fastCharge rows r)
    | none => false
  | 2 => if h : i < 15 then decide (12 < numericLoad rows ⟨i,h⟩) else false
  | _ => match rows[i]? with
    | some r => !fastTripleAt rows rows.eraseDups r
    | none => false

theorem rejectAt_sound (rows : List Nat) (hint : Nat) (accepted : rejectAt rows hint = true) :
    rowTest rows = false := by
  apply Bool.eq_false_iff.mpr
  intro pass
  rw [← fastRowTest_eq] at pass
  obtain ⟨pref,triple⟩ := Bool.and_eq_true_iff.mp pass
  obtain ⟨perRow,perCol⟩ := Bool.and_eq_true_iff.mp pref
  have valid (r) (hr : r ∈ rows) := Bool.and_eq_true_iff.mp (List.all_eq_true.mp perRow r hr)
  unfold rejectAt at accepted
  dsimp only at accepted
  split at accepted
  · split at accepted
    next r he => simp [((valid r (List.mem_of_getElem? he)).1)] at accepted
    next => contradiction
  · split at accepted
    next r he =>
      have le := of_decide_eq_true (valid r (List.mem_of_getElem? he)).2
      exact (not_lt_of_ge le) (of_decide_eq_true accepted)
    next => contradiction
  · split at accepted
    next h =>
      have le := of_decide_eq_true (List.all_eq_true.mp perCol ⟨hint/4,h⟩ (List.mem_finRange _))
      exact (not_lt_of_ge le) (of_decide_eq_true accepted)
    next => contradiction
  · split at accepted
    next r he =>
      have ok := List.all_eq_true.mp triple r (List.mem_eraseDups.mpr (List.mem_of_getElem? he))
      simp [ok] at accepted
    next => contradiction

example : rejectAt [15,240] 0 = true := by decide +kernel
example : rejectAt [15,15,15,113,113] 1 = true := by decide +kernel
example : rejectAt [15,23,39] 3 = true := by decide +kernel
example : rejectAt [15,113] 250 = false := by decide +kernel

#print axioms rejectAt_sound
end CoverForty.TwentySample
