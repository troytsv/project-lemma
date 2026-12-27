module

public import Lemma034.WarpDye
public import Lemma034.Tine
public import Lemma034.Lintel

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

theorem noHole (S : Script D) (o : D.okay h) : ¬S.R (S.quad h).k := by
  have z := S.range.band _ (S.missingB o)
  have s : S.missing h<6*scale D := by simp only [quad] at z;omega
  exact fun t => Tine.missing S o (((Tine.layout S).highBand s).mp t)

theorem cornerColors (S : Script D) (o : D.okay h) :
    S.dye h (S.quad h).a=4 ∧ S.dye h ((S.quad h).a+(S.quad h).w)=4 ∧
    S.dye h (S.quad h).b=6 ∧ S.dye h ((S.quad h).b+(S.quad h).w)=6 ∧
    S.dye h (S.quad h).k= -24 := by
  have e : S.dye h (S.quad h).a=4 := (S.liftMark o false false).2
  refine ⟨e,(S.lifted o false (.inr rfl)).2,(S.liftMark o true false).2,
    (S.lifted o true (.inr rfl)).2,?_⟩
  have w := S.markRead o (inkOf h)
  rw [show inkOf h (.fresh h)= -20 by simp [inkOf]] at w
  unfold dye at e ⊢
  omega

theorem hue (S : Script D) (o : D.okay h) :
    Repeat.Hue S.R (S.lowRow h.b) S.A S.B (scale D) S.lastRow
      (S.quad h) (S.turn h) (S.dye h) := by
  refine ⟨S.range, Lintel.dims S o, Lintel.corners S o,
    ⟨S.missingB o,S.noHole o⟩, Lintel.diagonal S o,S.reversible o,
    ?_,⟨(S.fixNil h).moves.1,S.nilRead _⟩,?_,S.cornerColors o,?_,?_,?_,?_⟩
  · intro y a
    obtain ⟨z,r,p⟩ := switchLow h a
    rw [p.moves.1];exact r
  · intro i a
    exact (S.lifted o false a).1
  · intro i a
    have := labelHue a h
    omega
  · intro i a
    have v := rangeHue a h
    exact ⟨v.1,v.2.1⟩
  · exact fun _ t => (rangeHue t h).2.2
  intro i j x y a b c d e
  exact linear (S:=S) (.inr (.inl a)) b c d e h
end Script
end Chomp.Loom
