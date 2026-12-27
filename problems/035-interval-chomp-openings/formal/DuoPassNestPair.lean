import DuoPassNestMate
import CrestPassShaded
import ZeroPassPaired
namespace Screen.DuoPass.Film
open Interval Current.Wide.Arch Current.Wide.Arch.CrestPass
open Current.Wide.Arch.Profile Current.Wide.Arch.CrestRead
noncomputable section
variable {a c k m d l n i j x y t b r z u v : Nat} {P Q W : Board}
set_option maxRecDepth 5000
set_option maxHeartbeats 2400000
open Screen.Coast Layers

open Middle

open FifthHigh Narrow

namespace Nest

namespace Loom
variable (s:Bounds a c k m) (h:Loom a c k m i P)
include s h


theorem pairY (e:ys a k P%2=1) (p:P x) (l:4*a+k<x) : Answer a c P (3*a+1) x := by
  have :=s.sum;have :=s.offset;have :=s.w;have :=s.l;have :=h.iu;have :=h.il;have :=h.ie
  have :=h.cap _ p
  let R:=duo a c P (3*a+1) x
  have f:Room a c (3*a) R:=kept s.toSize h.f (by omega) (by omega)
  have q₀:R (3*a):=⟨⟨h.q0,by unfold D;omega⟩,by unfold D;omega⟩
  have q₁:¬R (3*a+1):=fun b=>b.1.2 (.inl rfl)
  have cap (z) (v:R z) (w:4*a≤z):4*a+k+(i+1)<z ∧ z<5*a:=by
    have :=h.cap _ v.1.1;have :=v.1.2;unfold D at this;omega
  have d : hs a R%2=0:=by
    unfold R duo;rw [FifthHigh.extra (by omega),Dawn.dual s h.q1 (by omega) (by omega)];have :=h.par;omega
  have y:ys a k R%2=0:=by
    have t:=popDrop (Q:=R) (by omega : 4*a+k+1≤x) (by omega : x<5*a) p (by
      intro j l u;unfold R;rw [duo_eq];apply and_congr_right;intro p
      have :=h.cap _ p;unfold Gone D;omega)
    unfold ys at e ⊢;omega
  refine ⟨h.q1,⟨p,by unfold D;omega⟩,?_⟩
  rcases (h.v.resolve_left (by rintro ⟨g,_⟩;omega)).2 with night|⟨r,b,u,o,bits⟩
  · exact paired s f q₀ q₁ (fun j b t=>⟨⟨h.middle s p l (by omega) j b t,by unfold D;omega⟩,
      by unfold D;omega⟩) (fun _ p t=>by have :=cap _ p (by omega);omega) d y
      ⟨fun p=>by have :=cap _ p (by omega);omega,fun p=>False.elim (night p.1.1)⟩
      (fun p=>night (Islands.down s h.f p.1.1 (by omega) (by unfold D;omega)))
  refine shaded s f h.il h.ie b u o q₀ q₁ ?_ ?_ ?_ d y
  · intro j l u e;rw [duo_eq,duo_eq,h.qp _ l u e]
    exact and_congr_right fun _=>by unfold Gone D;omega
  · intro j l u;rw [duo_eq,and_iff_left (by unfold Gone D;omega)];exact bits _ l u
  intro z p w
  have :=cap _ p w
  refine ⟨by omega,?_⟩
  apply Nat.lt_of_not_ge;intro z'
  have :=(bits (k+r) (by omega) (by omega)).mp
    (Islands.down s h.f p.1.1 (by omega) (by unfold D;omega))
  omega
end Loom
#print axioms Loom.pairY
end Nest
end
end Screen.DuoPass.Film
