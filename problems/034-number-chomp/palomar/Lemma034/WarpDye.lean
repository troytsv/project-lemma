module

public import Lemma034.WarpRoll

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

theorem light (v : S.E x) (h : Block) : -6≤S.read (inkOf h) x ∧
    S.read (inkOf h) x≤6 ∧ (0≤S.read (inkOf h) x ∨ S.read (inkOf h) x≤ -4) := by
  rcases v with ⟨c,g,rfl⟩
  rw [S.cellRead g];exact colorBound _ _

theorem labelHue (v : S.A x) (h : Block) : -6≤S.dye h x ∧ S.dye h x≤6 := by
  rcases v with ⟨x,g,rfl⟩
  unfold dye
  rw [lowRead g]
  exact ⟨(light g h).1,(light g h).2.1⟩

theorem rangeHue (v : small S.A S.B x) (h : Block) :
    -27≤S.dye h x ∧ (S.dye h x≤ -20 ∨ -16≤S.dye h x) ∧
    (S.dye h x= -20 → ∃ y, S.A y ∧ y+x=(S.quad h).a+(S.quad h).k) := by
  rcases v with rfl|a|⟨z,g,rfl⟩
  · unfold dye;rw [S.nilRead];omega
  · have := labelHue a h
    omega
  unfold dye
  rw [aboveRead g]
  rcases g with ⟨_,i,j,u,w,rfl⟩|⟨h',i,o,r,e⟩
  · rw [addRead u w]
    have := light u h
    have := light w h
    omega
  rw [correct (bonus o r e _) (by decide)]
  have := light r h
  by_cases b : h'=h
  · subst h'
    rw [show inkOf h (.fresh h) = -20 by simp [inkOf]]
    refine ⟨by omega,by omega,fun _ => ⟨_,⟨i,r,rfl⟩,?_⟩⟩
    have := S.missingVal o
    simp only [quad]
    omega
  rw [show inkOf h (.fresh h')=0 by simp [inkOf,b]]
  omega

theorem liftMark (S : Script D) (o : D.okay h) (s t : Bool) :
    S.turn h (24*scale D+S.raw (.strip h s t))=24*scale D+S.raw (.strip h (!s) t) ∧
    S.dye h (24*scale D+S.raw (.strip h s t))=(if s then 6 else 4) := by
  have v : S.E (S.raw (.strip h s t)) := ⟨.raw (.strip h s t),o,rfl⟩
  have e := S.stepRaw h (.strip h s t)
  simp [twin] at e
  unfold turn dye
  rw [lowRead v,lowRead v,correct (S.rawSpell (r₁:=.strip h s t) o _) (by decide),
    correct (S.rawSpell (r₁:=.strip h s t) o _) (by decide)]
  refine ⟨?_,by simp [bare,inkOf]⟩
  omega

theorem riseStep (S : Script D) (h : Block) (s : Bool) :
    S.raw (.strip h s true)=S.point h s+Repeat.width h.d := by
  have e (s l : Bool) : Row.strip h s l≠last := by unfold last; nofun
  simp only [point, raw, zone, ite_eq_right (e s true), ite_eq_right (e s false), bare, up, Nat.add_zero]

private theorem shiftOut {f : Nat → Nat} {g : Nat → Int} {L a b d x y : Nat} {c : Int}
    (v : f (L+a)=L+b ∧ g (L+a)=c)
    (w : f (L+x)=L+y ∧ g (L+x)=c)
    (s : x=a+d) (t : y=b+d) (e : i=0 ∨ i=d) :
    f (L+a+i)=L+b+i ∧ g (L+a+i)=c := by
  rcases e with rfl|rfl
  · simp only [Nat.add_zero];exact v
  rw [Nat.add_assoc,Nat.add_assoc L b,← s,← t];exact w

theorem lifted (S : Script D) (o : D.okay h) (s : Bool) (a : i=0 ∨ i=Repeat.width h.d) :
    S.turn h (24*scale D+S.point h s+i)=24*scale D+S.point h (!s)+i ∧
    S.dye h (24*scale D+S.point h s+i)=(if s then 6 else 4) :=
  shiftOut (S.liftMark o s false) (S.liftMark o s true) (S.riseStep h s) (S.riseStep h (!s)) a

end Script
end Chomp.Loom
