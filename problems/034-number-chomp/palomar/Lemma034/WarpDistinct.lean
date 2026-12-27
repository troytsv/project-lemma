module

public import Lemma034.WarpScores

@[expose] public section

namespace Chomp.Loom
open Numbers Series Fan Exchange Box Spikes Actual Fence Band Circuit Garden Table
variable {Z : Chain.Net} {J d i j k a b p q r z x y : Nat}
variable {D : Grid Z} {N : Nat} {u : Cell → Nat} {f : Nat → Nat} {h : Block}
variable {r₁ r₂ : Row} {c v : Cell} {t l m n : Nat}
variable {S : Script D} {F : Lamp} {I O : Int}
def dash (i : Nat) : Lamp
  | .mid j => if i=j then 1 else 0
  | _ => 0

def degree : Lamp
  | .mid _ => 1
  | _ => 0

def pin (r : Row) : Lamp
  | .base q => if q=bare r then 1 else 0
  | _ => 0

theorem sameRow {r s : Row} (e : bare r=bare s)
    (g : up r<up s+10) (k : up s<up r+10) : r=s := by
  cases r <;> cases s <;> simp only [bare] at e <;> try exact e
  all_goals try contradiction
  case pad.pad => rfl
  case strip.strip a b c d f l =>
    simp only [Row.strip.injEq] at e
    obtain ⟨rfl,rfl,_⟩ := e
    cases c <;> cases l <;> try rfl
    all_goals simp only [up,Repeat.width] at g k;omega

theorem zone_same {r s : Row} (e : bare r=bare s) : zone r=zone s := by
  have z (x : Row) : zone (bare x)=zone x := by
    cases x <;> simp [zone,bare,last]
  rw [← z r,e,z]

namespace Script

theorem injTop (a : i<D.length) (b : j<D.length) (e : S.top i=S.top j) : i=j := by
  have t := (S.topSpell a (dash i)).near (S.topSpell b (dash i)) (by decide) (by omega) (by omega)
  by_cases w : i=j
  · exact w
  simp [dash,w] at t

theorem injRow (a : D.valid r₁) (b : D.valid r₂)
    (e : S.raw r₁<S.raw r₂+10) (g : S.raw r₂<S.raw r₁+10) : r₁=r₂ := by
  have t := (S.rawSpell a (pin r₁)).near (S.rawSpell b (pin r₁)) (by decide) (by omega) (by omega)
  have u : bare r₂=bare r₁ := by
    apply Classical.byContradiction
    intro bad
    simp [pin,bad] at t
  unfold raw at e g
  rw [zone_same u,u] at e g
  exact sameRow u.symm (by omega) (by omega)

theorem injCell (a : D.good c) (b : D.good v)
    (e : S.atCell c<S.atCell v+10) (g : S.atCell v<S.atCell c+10) : c=v := by
  have t (F : Lamp) := (S.cellSpell a F).near (S.cellSpell b F) (by decide) (by omega) (by omega)
  have w := t degree
  cases c <;> cases v <;> simp [score,degree] at w
  case raw.raw r s =>
    exact congrArg Cell.raw (injRow (S:=S) (r₁:=r) (r₂:=s) a b e g)
  case comp.comp r i s j =>
    have u := t (dash i)
    have q : i=j := by
      apply Classical.byContradiction
      intro bad
      simp [score,dash,bad] at u
    subst j
    have l := S.topBound (i:=i) a.2.1
    have z := S.rawBound (r₁:=r) a.1
    have y := S.rawBound (r₁:=s) b.1
    simp only [atCell] at e g
    have x := injRow (S:=S) (r₁:=r) (r₂:=s) a.1 b.1 (by omega) (by omega)
    rw [x]
  case dot.dot i j =>
    have u := t (dash i)
    by_cases q : i=j
    · rw [q]
    simp [score,dash,q] at u
end Script
end Chomp.Loom
