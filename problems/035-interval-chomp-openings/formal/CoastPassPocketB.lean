import CoastPassPocketQ
namespace Screen.Coast
open Interval Layers Current.Wide.Arch
open Current.Wide.Arch.Profile Current.Wide.Arch.CrestRead Current.Wide.Arch.CrestPass
noncomputable section
variable {a c k n i j r x y z t b v : Nat} {P Q R : Board}
set_option maxHeartbeats 2400000
set_option maxRecDepth 5000
namespace Bay
open Narrow Shore Screen.DuoPass

theorem popB {l u:Nat} (h:l≤x) (v:x<u) (p:P x) (g:l≤y) (w:y<u)
    (q:P y) (ne:y≠x) (r:u≤a+l) (c:Nat) : pop (duo a c P x y) l u+2=pop P l u := by
  have m:=popDrop (P:=P) (Q:=cut a c P x) h v p (by
    intro z l u;unfold cut D;exact and_congr_right fun _=>by omega)
  have d:=popDrop (P:=cut a c P x) (Q:=duo a c P x y) g w
    ⟨q,by unfold D;omega⟩ (by intro z l u;unfold duo cut D;exact and_congr_right fun _=>by omega)
  omega
variable (s : Bounds a c k n) (h : Pocket a c k n i j r P)
include s h

theorem Pocket.playB (e:i%2=0) (l:5*a<x) (p:P x) : ¬goodAt a c off P x := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w;have :=s.e;have :=s.odd
  have :=h.idx;have :=h.gap
  have u:=h.cap _ p
  by_cases i2:i=2
  · rw [show x=5*a+1 by omega];exact ((h.arc s (by omega:2≤i) (by omega) e (by omega)).flip (by unfold D;omega)).reject
  rintro ⟨_,d⟩
  apply (recursion.mp d).2
  let R:=duo a c P x (3*a+i)
  refine ⟨3*a+i,⟨h.f.haveAt _ (by omega) (by omega),by unfold D;omega⟩,
    Wing.BPos.Path.loss (P:=R) (i:=i) (j:=j) s
      ⟨CrestPass.kept s.toSize (h.foot s).room (by omega) (by omega),by omega,?_,?_,
       fun _ q=>h.cap _ q.1.1,?_⟩⟩
  · intro z v;unfold R duo cut D;rw [and_iff_right (h.f.haveAt (3*a+z) (by omega) (by omega))];omega
  · intro z v w;unfold R duo cut D
    by_cases b:z=4*a
    · rw [and_iff_right (h.f.haveAt _ (by omega) (by omega))];omega
    rw [h.top z (by omega) (by omega)];omega
  rw [holeCount (P:=R) (i:=x) (by omega:5*a+1≤5*a+i) (by omega) l (by
    intro z l u;unfold R duo cut D;rw [and_iff_right (h.b e z l u)];omega)]
  split <;>omega

theorem Pocket.passB (o:i%2=1) (l:5*a<x) (p:P x) :
    ∃ y,cut a c P x y ∧ Pocket a c k n i j r (duo a c P x y) := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w;have :=s.e;have :=s.odd
  have :=h.idx;have :=h.gap
  change 5*a+1≤x at l
  have u:=h.cap _ p
  obtain ⟨y,g,v,q,ne⟩:=popOther l u p (h.par o)
  have d:=popB l u p g v q ne (by omega:5*a+i≤a+(5*a+1)) c
  refine ⟨y,⟨q,by unfold D;omega⟩,
    ⟨⟨(h.f.toReady.keep s.toSize (by omega)).keep s.toSize (by omega),
      fun _ l u=>⟨⟨h.f.haveAt _ l u,by unfold D;omega⟩,by unfold D;omega⟩⟩,
    h.idx,h.gap,?_,fun _ q=>h.cap _ q.1.1,by intro e;omega,by intro _;have :=h.par o;omega⟩⟩
  intro z l u;unfold duo cut D;rw [h.top z l u];omega

#print axioms Pocket.playB
#print axioms Pocket.passB
end Bay
end
end Screen.Coast
