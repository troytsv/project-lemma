module

public import Lemma040.EightBase
public import Lemma040.ALColumnPhysical
public import Lemma040.C16Board
public import Mathlib.Data.Fintype.Fin

@[expose] public section

namespace Eight
open Column Finset
set_option autoImplicit false

abbrev Point := Fin 27
def pop (a : Point → Nat) (j : Nat) :=
  (univ.filter (fun i => (a i).testBit j)).card
def popLow (a : Point → Nat) (j : Nat) :=
  (univ.filter (fun i => count (a i) = 4 ∧ (a i).testBit j = true)).card
def nLow (a : Point → Nat) :=
  (univ.filter (fun i => count (a i) = 4)).card

structure Family where
  row : Point → Nat
  bounded : ∀ i, row i < 2^16
  large : ∀ i, 4 ≤ count (row i)
  hit : ∀ i j, intersects (row i) (row j)
  load : ∀ j < 16, pop row j = 8

def Marked (s : Pos) (a : Point → Nat) : Prop :=
  if s.tag = 9 then ∀ j < 16, popLow a j ≤ popLow a 0
  else (∀ j < 16, popLow a j ≤ s.tag % 10) ∧
       ∃ j < 16, popLow a j = s.tag % 10

structure Occurs (s : Pos) (a : Family) : Prop where
  present : ∀ y ∈ s.paid, ∃ i, a.row i = y
  maximum : Marked s a.row
  fixed : allLow s.paid ≠ true → nLow a.row = lows s.paid

def Refuted (s : Pos) : Prop := ∀ a : Family, Occurs s a → False
def start : Pos := ⟨9,[]⟩

/-- Selection carries the physical witness needed when transporting a link. -/
structure Choice (s : Pos) (a : Family) (x : Nat) : Prop where
  present : x = 0 ∨ ∃ i, a.row i = x
  close : s.tag = 9 → x = 0 → popLow a.row 0 = s.paid.length
  finalLows : 5 ≤ count x → nLow a.row = lows s.paid

end Eight
