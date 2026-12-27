import CrossRimDone
import CrestPassMidLand
namespace Screen.Coast.Cross
open Interval Layers Current.Wide.Arch Current.Wide.Arch.Profile Current.Wide.Arch.CrestRead Current.Wide.Arch.CrestPass
open Screen.Coast Screen.Coast.Narrow
noncomputable section
variable {a c k n m i j r x y z t b s u v : Nat} {P Q W : Board}
set_option maxHeartbeats 3800000
set_option maxRecDepth 5000

open Screen.DuoPass

theorem highH (s:Bounds a c k m) (f:Room a c (4*a+1) P) (e : pop P (4*a+k+2) (5*a-1)%2=0) :
    Answer a c P (4*a-1) (3*a+1) := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w;have :=s.e
  let W:Board:=fun z=>P z ∧ 4*a+k+2≤z ∧ z<5*a-1
  apply f.pairOn (by omega) (by omega) (by omega) (by omega) (by unfold D;omega)
  have eq:duo a c P (4*a-1) (3*a+1)=augment (EdgeFifth.foot a c) W:=by
    funext z;apply propext
    unfold augment EdgeFifth.foot W duo cut
    constructor
    · rintro ⟨⟨p,u⟩,d⟩;unfold D at u d
      by_cases g:z≤4*a
      · exact .inl ⟨f.ok.1 _ p,by omega⟩
      exact .inr ⟨p,by omega⟩
    rintro (⟨p,g,d,y⟩|⟨p,l,u⟩)
    · have q:P z:=by
        by_cases v:2*a≤z
        · exact f.haveAt _ v (by omega)
        have :=p.1;have w:=p.2
        rw [←Physical.monoid s.region.2.1,Interval.member s.region] at w
        exact f.gen _ (by omega) (by omega)
      exact ⟨⟨q,by unfold D;omega⟩,by unfold D;omega⟩
    exact ⟨⟨p,by unfold D;omega⟩,by unfold D;omega⟩
  rw [eq]
  apply EdgeFifth.fullLast s (fun _ b=>b.2)
  rw [popEq (Q:=P) (by intro z l r;exact and_iff_left ⟨l,r⟩)]
  exact e


theorem lastLow (sz : Bounds a c k n) (f : Room a c (3*a) P)
    (q0 : P (3*a)) (q1 : P (3*a+1)) (v : ∃ j, n<j ∧ j≤k ∧ P (3*a+j))
    (cap : ∀ y, P y → y≤4*a+n+1) (d : even a P) (x : Nat) (b : x≤3*a) :
    ¬goodAt a c off P x := by
  have :=sz.sum;have :=sz.offset;have :=sz.l;have :=sz.w
  by_cases r : x≤2*a+k ∨ x=3*a
  · exact lowD sz f q0 q1 x r
  let R:=GapPass.short a P
  have w : Loss a c off R := by
    obtain ⟨j,l,u,q⟩:=v
    refine bareAny sz (GapPass.shorten f) ⟨q0,by omega⟩ (fun _ p=>p.2) (.inl ⟨q1,by omega⟩) ?_
      ⟨j,l,u,q,by omega⟩
    rw [popEq (Q:=CrestPass.hole a P)]
    · exact d
    exact fun i l u=>not_congr (and_iff_left (by omega))
  have t : cut a c P x=cut a c R x := by
    funext z;apply propext
    refine ⟨fun p=>⟨⟨p.1,?_⟩,p.2⟩,fun p=>⟨p.1.1,p.2⟩⟩
    have d:=p.2;unfold D at d;have :=cap z p.1;omega
  exact fun p=>(recursion.mp w).2 ⟨x,⟨p.1,by omega⟩,t ▸ p.2⟩

#print axioms highH
#print axioms lastLow

end
end Screen.Coast.Cross
