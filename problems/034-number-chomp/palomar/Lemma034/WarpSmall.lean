module

public import Lemma034.WarpPlant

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

theorem bonus (v : D.okay h) (r : S.E x) (e : S.seed h=x+y) (F : Lamp) :
    Spells S y 4 F (F (.fresh h)-S.read F x) := by
  have := (S.seedSpell v F).remove (rowSpell r F) (by omega)
  rwa [show S.seed h-x=y by omega] at this

theorem addRead (a : S.E x) (b : S.E y) (F : Lamp) :
    S.read F (x+y)=S.read F x+S.read F y :=
  correct ((rowSpell a F).append (rowSpell b F)) (by decide)

theorem spareSpell (s : S.spare x) (F : Lamp) :
    Spells S x 6 F (S.read F x) := by
  rcases s with ⟨_,a,b,p,q,rfl⟩|⟨u,i,o,r,e⟩
  · exact mark ((rowSpell p F).append (rowSpell q F)) (by decide)
  exact (mark (bonus o r e F) (by decide)).promote (by decide)

theorem upperSpell (s : S.B x) (F : Lamp) :
    Spells S x 6 F (S.read F x) := by
  rcases s with ⟨_,a,rfl⟩
  exact mark (S.translated (spareSpell a F) 48) (by decide)

theorem oneSpell (s : small S.A S.B x) (F : Lamp) :
    Spells S x 6 F (S.read F x) := by
  rcases s with rfl|a|b
  · exact (mark (Spells.zero S F) (by decide)).promote (by decide)
  · exact (lowSpell a F).promote (by decide)
  exact upperSpell b F

theorem sumEq (a : small S.A S.B x) (b : small S.A S.B y)
    (c : small S.A S.B i) (d : small S.A S.B j)
    (e : x+y<i+j+19) (g : i+j<x+y+19) (F : Lamp) :
    S.read F x+S.read F y=S.read F i+S.read F j :=
  ((oneSpell a F).append (oneSpell b F)).near
    ((oneSpell c F).append (oneSpell d F)) (by decide) e g

theorem lowRead (s : S.E x) (F : Lamp) :
    S.read F (24*scale D+x)=S.read F x :=
  correct (S.translated (rowSpell s F) 24) (by decide)

theorem aboveRead (s : S.spare x) (F : Lamp) :
    S.read F (48*scale D+x)=S.read F x :=
  correct (S.translated (spareSpell s F) 48) (by decide)

theorem seedRead (g : D.okay h) (r : S.E x) (e : S.seed h=x+y) (F : Lamp) :
    S.read F (48*scale D+y)=F (.fresh h)-S.read F x :=
  correct (S.translated (bonus g r e F) 48) (by decide)

theorem pointRead (S : Script D) (g : D.okay h) (s : Bool) (F : Lamp) :
    S.read F (S.point h s)=F (.base (.strip h s false)) :=
  correct (S.rawSpell (r₁:=.strip h s false) g F) (by decide)

theorem nilRead (S : Script D) (F : Lamp) : S.read F 0=0 :=
  correct (Spells.zero S F) (by decide)

theorem markRead (S : Script D) (g : D.okay h) (F : Lamp) :
    S.read F (S.quad h).a+S.read F (S.quad h).k=F (.fresh h) := by
  simp only [quad]
  rw [lowRead (S.pointCell g false), seedRead g (S.pointCell g false) (S.missingVal g)]
  omega

end Script
end Chomp.Loom
