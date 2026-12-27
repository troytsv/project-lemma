import TiltNestTake
namespace Screen.DuoPass.FifthHigh
open Interval Layers Current.Wide.Arch
open Current.Wide.Arch.Profile Current.Wide.Arch.CrestRead Current.Wide.Arch.CrestPass
noncomputable section
namespace Croft
open UpperShelf
open Screen.Coast
variable {a c k m n r i j h g l t u v x y z b : Nat} {P Q R : Board}
set_option maxRecDepth 5000
set_option maxHeartbeats 4200000



theorem Garden.bare (s : Bounds a c k m) (u : Garden a c k m b g h t P) :
    Loss a c off (fun z=>P z ∧ z<4*a) := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w;have :=s.e
  have :=u.l;have :=u.ge;have :=u.le;have :=u.top;have :=u.hE;have :=u.tE;have :=u.gO
  have f : Ready a c (fun z=>P z ∧ z<4*a) :=
    ⟨⟨fun _ p=>u.f.ok.1 _ p.1,fun y p x d l w=>⟨u.f.ok.2 y p.1 x d l w,by have :=p.2;omega⟩⟩,
      fun _ l v=>⟨u.f.gen _ l v,by omega⟩⟩
  refine u.finish (i:=1) s .base f (fun _ p=>p.2) (fun _ b=>and_iff_left (by omega))
    (by omega) (by omega) (by intro;contradiction) (by intro;contradiction) (by intro;contradiction) ?_
  intro z l;simp [show 3*a+z<4*a by omega]

theorem Garden.low (s : Bounds a c k m) (u : Garden a c k m b g h t P)
    (l : 1≤i) (r : i<h) (p : P (3*a+i)) : Answer a c P (3*a+i) (3*a+h) := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w;have :=s.e
  have :=u.l;have :=u.ge;have :=u.le;have :=u.top;have :=u.hE;have :=u.tE;have :=u.gO
  refine ⟨p,⟨u.highQ _ (by omega) (by omega),by unfold D;omega⟩,?_⟩
  refine u.finish (i:=i) s .low ((u.f.keep s.toSize (by omega)).keep s.toSize (by omega)) ?_ ?_
    l r (by intro;contradiction) (fun _=>p) (by intro;contradiction) ?_
  · intro z q;by_cases w:z<4*a
    · exact w
    have :=u.cap _ q.1.1 (by omega);exact False.elim (q.2 (by unfold D;omega))
  · intro z w;unfold duo cut;exact ⟨fun p=>p.1.1,fun p=>⟨⟨p,by unfold D;omega⟩,by unfold D;omega⟩⟩
  intro z w;simp only [duo,cut,D,and_assoc];apply and_congr_right;intro;simp;omega

theorem Garden.high (s : Bounds a c k m) (u : Garden a c k m b g h t P)
    (l : 4≤i) (r : i<h) (p : P (3*a+k+i)) : Answer a c P (3*a+k+i) (3*a+(m+1)) := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w;have :=s.e
  have :=u.l;have :=u.ge;have :=u.le;have :=u.top;have :=u.hE;have :=u.tE;have :=u.gO
  refine ⟨p,⟨u.highQ _ (by omega) (by omega),by unfold D;omega⟩,?_⟩
  refine u.finish (i:=i) s .high ((u.f.keep s.toSize (by omega)).keep s.toSize (by omega)) ?_ ?_
    (by omega) r (fun _ => l) (by intro;contradiction) (fun _=>by rwa [←Nat.add_assoc]) ?_
  · intro z q;by_cases w:z<4*a
    · exact w
    have :=u.cap _ q.1.1 (by omega);exact False.elim (q.2 (by unfold D;omega))
  · intro z w;unfold duo cut;exact ⟨fun p=>p.1.1,fun p=>⟨⟨p,by unfold D;omega⟩,by unfold D;omega⟩⟩
  intro z w;simp only [duo,cut,D,and_assoc];apply and_congr_right;intro;simp;omega
#print axioms Garden.bare
#print axioms Garden.low
#print axioms Garden.high

end Croft
end
end Screen.DuoPass.FifthHigh

