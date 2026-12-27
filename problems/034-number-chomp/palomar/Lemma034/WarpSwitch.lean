module

public import Lemma034.WarpSmall

@[expose] public section

namespace Chomp.Loom
open Numbers Series Fan Exchange Box Spikes Actual Fence Band Circuit Garden Table
variable {Z : Chain.Net} {J d i j k a b p q r z x y : Nat}
variable {D : Grid Z} {N : Nat} {u : Cell → Nat} {f : Nat → Nat} {h : Block}
variable {r₁ r₂ : Row} {c v : Cell} {t l m n : Nat}
variable {S : Script D} {F : Lamp} {I O : Int}
open Marks4 Sparse
variable {h' : Block} {ε : Bool}
def inkOf (h : Block) : Lamp
  | .fresh v => if v=h then -20 else 0
  | .base (.strip v s _) => if v=h then (if s then 6 else 4) else 0
  | _ => 0

def owned (h : Block) : Row → Prop
  | .strip v _ _ => v=h
  | _ => False

def belongs (h : Block) : Cell → Prop
  | .raw r | .comp r _ => owned h r
  | _ => False

theorem ownUnique (g : belongs h c) (t : belongs h' c) : h=h' := by
  cases c with
  | dot => contradiction
  | raw r | comp r i =>
    cases r <;> try contradiction
    exact Eq.trans (Eq.symm g) t

theorem colorBound (h : Block) (c : Cell) : -6≤score (inkOf h) c ∧ score (inkOf h) c≤6 ∧
    (0≤score (inkOf h) c ∨ score (inkOf h) c≤ -4) := by
  cases c with
  | dot => exact by simp [score,inkOf]
  | raw r | comp r i =>
    cases r <;> simp [score,inkOf,bare]
    all_goals split <;> try split
    all_goals omega

namespace Script
variable (S : Script D)
def slide (h : Block) : Lamp
  | .base (.strip v s _) =>
      if v=h then (S.point h (!s):Int)-S.point h s else 0
  | _ => 0

noncomputable def turn (h : Block) (x : Nat) := ((x:Int)+S.read (S.slide h) x).toNat
noncomputable def dye (h : Block) := S.read (inkOf h)

theorem outside (a : ¬belongs h c) :
    score (inkOf h) c=0 ∧ score (S.slide h) c=0 := by
  cases c with
  | dot => exact ⟨rfl,rfl⟩
  | raw r | comp r i =>
    cases r <;> simp [belongs,owned] at a <;> simp [score,bare,inkOf,slide,a]

theorem uncharged (g : D.good c) (a : ¬belongs h c) :
    S.turn h (24*scale D+S.atCell c)=24*scale D+S.atCell c ∧
    S.dye h (24*scale D+S.atCell c)=0 := by
  have v : S.E (S.atCell c) := ⟨_,g,rfl⟩
  obtain ⟨b,k⟩ := S.outside a
  unfold turn dye
  rw [lowRead v, lowRead v, S.cellRead g, S.cellRead g,k,b]
  omega
end Script
end Chomp.Loom
