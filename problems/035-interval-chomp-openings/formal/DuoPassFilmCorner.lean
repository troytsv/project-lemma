import DuoPassFilmLoop
namespace Screen.DuoPass.Film
open Interval Current.Wide.Arch Current.Wide.Arch.CrestPass
open Current.Wide.Arch.Profile Current.Wide.Arch.CrestRead
noncomputable section
variable {a c k m d l n i j x y t b r z u v : Nat} {P Q W : Board}
set_option maxRecDepth 5000
set_option maxHeartbeats 2400000
open Screen.Coast Layers

open Middle


theorem Field.corner (s:Bounds a c k m) (h:Field a c k m 2 t P)
    (win:∀ x,4*a+t≤x → x≤4*a+k+t → ¬goodAt a c off (duo a c P x (5*a)) (4*a-1) →
        Loss a c off (duo a c P x (5*a))) : ¬goodAt a c off P (5*a) := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w;have :=h.lo;have :=h.hi
  obtain ⟨x,⟨_,l,u⟩,e⟩:=h.hop s
  have q:=h.belt x l u
  let R:=duo a c P x (5*a)
  have g:Land a c k m R:=by
    refine ⟨⟨(h.f.toReady.keep s.toSize (by omega)).keep s.toSize (by omega),
      fun _ l u=>⟨⟨h.f.haveAt _ l u,by unfold D;omega⟩,by unfold D;omega⟩⟩,?_⟩
    intro z p w;have :=h.top z p.1.1;have :=p.1.2;unfold D at this;omega
  have ans:Answer a c P x (5*a):=
    ⟨q,⟨h.b0,by unfold D;omega⟩,win _ l u (g.highH s e).reject⟩
  exact (ans.flip (by unfold D;omega)).reject
#print axioms Field.corner
end
end Screen.DuoPass.Film
