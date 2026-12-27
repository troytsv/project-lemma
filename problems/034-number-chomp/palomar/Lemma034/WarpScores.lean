module

public import Lemma034.WarpBase

@[expose] public section

namespace Chomp.Loom
open Numbers Series Fan Exchange Box Spikes Actual Fence Band Circuit Garden Table
variable {Z : Chain.Net} {J d i j k a b p q r z x y : Nat}
variable {D : Grid Z} {N : Nat} {u : Cell → Nat} {f : Nat → Nat} {h : Block}
variable {r₁ r₂ : Row} {c v : Cell} {t l m n : Nat}
variable {S : Script D} {F : Lamp} {I O : Int}
def score (F : Lamp) : Cell → Int
  | .raw r => F (.base (bare r))
  | .comp r i => F (.mid i)+F (.mid i)-F (.base (bare r))
  | .dot i => F (.mid i)

namespace Script
variable (S : Script D)
theorem midSpell (g : i<D.length) (F : Lamp) : Spells S (S.mid i) 1 F (F (.mid i)) :=
  by unfold mid;simpa only [Nat.add_zero] using Spells.single (k:=.mid i) S F 50 g (d:=0) (by decide)

theorem seedSpell (g : D.okay h) (F : Lamp) : Spells S (S.seed h) 1 F (F (.fresh h)) :=
  by unfold seed;simpa only [Nat.add_zero] using Spells.single (k:=.fresh h) S F 150 g (d:=0) (by decide)

theorem rawSpell (g : D.valid r₁) (F : Lamp) :
    Spells S (S.raw r₁) 1 F (F (.base (bare r₁))) :=
  Spells.single S F _ (tidy g) (rise g).1

theorem topSpell (g : i<D.length) (F : Lamp) :
    Spells S (S.top i) 2 F (F (.mid i)+F (.mid i)) :=
  (S.midSpell g F).append (S.midSpell g F)

theorem cellSpell (g : D.good c) (F : Lamp) :
    Spells S (S.atCell c) 3 F (score F c) := by
  cases c with
  | raw r => exact (S.rawSpell (r₁:=r) g F).promote (by decide)
  | comp r i =>
    have := S.rawBound (r₁:=r) g.1
    have := S.topBound (i:=i) g.2.1
    exact (S.topSpell (i:=i) g.2.1 F).remove (S.rawSpell (r₁:=r) g.1 F) (by omega)
  | dot i => exact (S.midSpell (i:=i) g.1 F).promote (by decide)

theorem cellRead (g : D.good c) (F : Lamp) : S.read F (S.atCell c)=score F c :=
  correct (S.cellSpell g F) (by decide)

abbrev E := D.rows S.atCell
abbrev T := D.tops S.top
abbrev G := D.team S.atCell
abbrev V := guard S.atCell
abbrev edge := S.atCell (.raw last)
abbrev A := Band.shift (24*scale D) S.E

theorem rowSpell {S : Script D} (g : S.E x) (F : Lamp) :
    Spells S x 3 F (S.read F x) := by
  rcases g with ⟨c,v,rfl⟩
  exact mark (S.cellSpell v F) (by decide)

theorem rowBound {S : Script D} (g : S.E x) :
    47*radix D<x ∧ x<53*radix D ∧ x%2=0 := by
  rcases g with ⟨c,v,rfl⟩
  exact S.cellBound v

theorem highRead (g : i<D.length) (F : Lamp) :
    S.read F (S.top i)=F (.mid i)+F (.mid i) :=
  correct (S.topSpell g F) (by decide)

theorem pad (i : Nat) (F : Lamp) : Spells S (i*scale D) 0 F 0 := by
  unfold scale
  rw [← Nat.mul_assoc]
  exact Spells.layer S F _

theorem translated (e : Spells S x n F I) (i : Nat) :
    Spells S (i*scale D+x) n F I := by
  simpa using (S.pad i F).append e

theorem lowSpell {S : Script D} (a : S.A x) (F : Lamp) :
    Spells S x 3 F (S.read F x) := by
  obtain ⟨i,v,rfl⟩ := a
  exact mark (S.translated (rowSpell v F) 24) (by decide)
end Script
end Chomp.Loom
