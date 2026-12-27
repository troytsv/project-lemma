module

public import Lemma034.WarpSpare

@[expose] public section

namespace Chomp.Loom
open Numbers Series Fan Exchange Box Spikes Actual Fence Band Circuit Garden Table
variable {Z : Chain.Net} {J d i j k a b p q r z x y : Nat}
variable {D : Grid Z} {N : Nat} {u : Cell → Nat} {f : Nat → Nat} {h : Block}
variable {r₁ r₂ : Row} {c v : Cell} {t l m n : Nat}
variable {S : Script D} {F : Lamp} {I O : Int}
open Marks4 Sparse
variable {h' : Block} {ε : Bool}
namespace Script
theorem upperHop (a : S.spare i) (b : S.spare j) (p : S.Hop h i j) :
    S.Hop h (48*scale D+i) (48*scale D+j) := by
  unfold Hop at p ⊢
  rw [aboveRead a,aboveRead b]
  omega

theorem fixNil (S : Script D) (h : Block) : S.Hop h 0 0 := by
  unfold Hop
  rw [S.nilRead];simp

theorem runs (p : small S.A S.B x) (h : Block) :
    (S.turn h x:Int)=x+S.read (S.slide h) x := by
  suffices ∃ y, S.Hop h x y by
    obtain ⟨y,g⟩ := this
    rw [g.moves.1]
    exact g.1
  rcases p with rfl|r|⟨i,g,rfl⟩
  · exact ⟨_,S.fixNil h⟩
  · obtain ⟨y,_,v⟩ := switchLow h r
    exact ⟨y,v⟩
  obtain ⟨j,b,w⟩ := switchSpare h g
  exact ⟨_,upperHop g b w⟩

theorem exposed (w : S.addOn h i) (o : D.okay h) :
    ext S.R (scale D) (S.quad h) (48*scale D+i) := by
  refine ⟨?_,?_⟩
  · have := wide (w.sparse o)
    unfold scale;omega
  rcases w with p|rfl
  · exact .inl (.inr (.inr (.inl ⟨i,p,rfl⟩)))
  exact .inr rfl

theorem rolling (o : D.okay h) (w : S.addOn h i) :
    ∃ y, ext S.R (scale D) (S.quad h) y ∧ S.Hop h (48*scale D+i) y := by
  obtain ⟨j,p,q⟩ := switchAdd o w
  exact ⟨_,exposed p o,upperHop (w.sparse o) (p.sparse o) q⟩

theorem roll (o : D.okay h) (p : ext S.R (scale D) (S.quad h) x) :
    ∃ y, ext S.R (scale D) (S.quad h) y ∧ S.Hop h x y := by
  obtain ⟨e,u⟩ := p
  rcases u with (rfl|a|⟨i,r,rfl⟩|w)|rfl
  · exact ⟨0,⟨e,.inl (.inl rfl)⟩,S.fixNil h⟩
  · obtain ⟨y,v,t⟩ := switchLow h a
    have := S.range.label _ v
    exact ⟨y,⟨by omega,.inl this.1⟩,t⟩
  · exact rolling o (S:=S) (i:=i) (.inl r)
  · omega
  exact rolling o (S:=S) (i:=S.missing h) (.inr rfl)

theorem reversible (S : Script D) (o : D.okay h) :
    ∀ y, ext S.R (scale D) (S.quad h) y →
    ext S.R (scale D) (S.quad h) (S.turn h y) ∧ S.turn h (S.turn h y)=y := by
  intro y w
  obtain ⟨z,p,q⟩ := roll o w
  rw [q.moves.1,q.moves.2];exact ⟨p,rfl⟩

theorem linear (a : small S.A S.B x) (b : small S.A S.B y)
    (c : small S.A S.B i) (d : small S.A S.B j)
    (e : x+y=i+j) (h : Block) : S.turn h x+S.turn h y=S.turn h i+S.turn h j ∧
    S.dye h x+S.dye h y=S.dye h i+S.dye h j := by
  have p := sumEq a b c d (by omega) (by omega)
  refine ⟨?_,p _⟩
  have := p (S.slide h)
  have := runs a h
  have := runs b h
  have := runs c h
  have := runs d h
  omega

theorem short (S : Script D) (o : D.okay h) :
    adjacent S.A (Repeat.width h.d) (S.turn h) := by
  intro x y i j a b c d r t
  have w : Repeat.width h.d ≤ 18 := by have := o.1;unfold Repeat.width;omega
  have e := sumEq (S:=S) (x:=x) (y:=y) (i:=i) (j:=j)
    (.inr (.inl a)) (.inr (.inl b)) (.inr (.inl c)) (.inr (.inl d))
    (by omega) (by omega) (S.slide h)
  have f (z : Nat) (r : S.A z) :
      (S.turn h z:Int)=z+S.read (S.slide h) z := runs (.inr (.inl r)) h
  have := f _ a
  have := f _ b
  have := f _ c
  have := f _ d
  omega
end Script
end Chomp.Loom
