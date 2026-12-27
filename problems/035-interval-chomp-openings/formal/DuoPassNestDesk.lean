import DuoPassNestRule
import CrestPassDawnHead
import DuoPassFilmHome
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

namespace Wave
variable (s:Bounds a c k m) (h:Wave a c k m i P)
include s h


theorem desk (p:P x) (l:4*a+3≤x) : Desk a c 1 (duo a c P x (4*a+2)) := by
  have :=s.sum;have :=s.offset;have :=s.w;have :=s.l;have :=h.iu;have :=h.il;have :=h.ie
  have :=h.cap _ p
  let R:=duo a c P x (4*a+2)
  have b:=h.head (4*a+2) (by omega) (by omega)
  have left:R (4*a+1):=⟨⟨h.head _ (by omega) (by omega),by unfold D;omega⟩,by unfold D;omega⟩
  have d := (Narrow.upperPair (a:=a) (by omega) (by omega) (by omega) (by omega) p b (by omega) c).2.2
    (4*a+1) (5*a) (by omega) (by omega) (by omega) (by omega) (by omega)
  have cnt:pop R (4*a+1) (4*a+3)=1:=by
    refine popSingle (by omega) (by omega) left ?_
    intro z l u v;have :=v.2;unfold D at this;omega
  have f:Room a c (4*a) R:=
    ⟨(h.f.toReady.keep s.toSize (by omega)).keep s.toSize (by omega),
      fun _ l u=>⟨⟨h.f.haveAt _ l u,by unfold D;omega⟩,by unfold D;omega⟩⟩
  refine ⟨f,fun z p=>h.cap _ p.1.1,?_,?_⟩
  · intro j u
    refine ⟨fun v=>?_,fun e=>e.symm ▸ left⟩
    have aa:4*a+j≠4*a:=fun w=>h.a0 (w ▸ v.1.1)
    have :=v.2;unfold D at this;omega
  have :=h.parity
  change pop R _ _ + 2 = _ at d
  rw [Rim.popAdd R (j:=4*a+3) (by omega) (by omega),cnt] at d
  change pop R _ _%2=0;omega

theorem oddH (l:1≤r) (u:r≤m) (e:pop P (4*a+k+3) (4*a+k+r)%2=1) :
    Answer a c P (3*a+(k+r)) (3*a+2) := by
  have :=s.sum;have :=s.offset;have :=s.w;have :=s.l;have :=h.iu;have :=h.il;have :=h.ie
  let R:=duo a c P (4*a+3) (4*a+2)
  have n:=h.desk s (h.head (4*a+3) (by omega) (by omega)) (by omega)
  have d:Dawn.headCount a k r R%2=1:=by
    unfold Dawn.headCount;rw [popEq (Q:=P) (by
      intro z l u;unfold R;rw [duo_eq];apply and_iff_left;unfold Gone D;omega)];exact e
  have b:=Dawn.oddH s (evenTop s) n l u d
  refine ⟨b.1.1.1,⟨b.2.1.1.1.1,b.2.1.2⟩,?_⟩
  suffices eq:duo a c P (3*a+(k+r)) (3*a+2)=duo a c R (3*a+(k+r)) (3*a+2) from
    eq.symm ▸ b.2.2
  funext z;apply propext
  refine ⟨fun q=>?_,fun q=>⟨⟨q.1.1.1.1,q.1.2⟩,q.2⟩⟩
  have :=h.cap _ q.1.1;have :=q.2;unfold D at this
  exact ⟨⟨⟨⟨q.1.1,by unfold D;omega⟩,by unfold D;omega⟩,q.1.2⟩,q.2⟩
end Wave
#print axioms Wave.oddH
end Nest
end
end Screen.DuoPass.Film
