import ZeroPassTiltShape
namespace Screen.DuoPass.FifthHigh.Slant
open Interval Layers Current.Wide.Arch Current.Wide.Arch.Profile Current.Wide.Arch.CrestRead Current.Wide.Arch.CrestPass
open Screen.Coast Screen.Coast.Narrow
noncomputable section
variable {a c k n m i j r x y z t b u v : Nat} {P Q W : Board}
set_option maxHeartbeats 3800000
set_option maxRecDepth 5000

open ZeroRead

theorem flipCount (l : 3*a<x) (u : x≤4*a) (p : P x) (e : hs a P%2=1) :
    hs a (cut a c P x)%2=0 := by
  unfold hs;rw [←Narrow.toggle l u p c];unfold hs at e;omega

theorem FirstY.clearH (s : Bounds a c k m) (g : Shape a c k m P) (v : FirstY a k t P)
    (e : hs a P%2=1) (l : 2≤j) (u : j≤t) (p : AtEnd.First a j P) :
    ∃ y,P y ∧ Loss a c off (cut a c P y) := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w; have :=v.limit s g
  have y:=v.h s g (i:=1) (by omega) (by omega)
  have w:=g.keep s (x:=3*a+(k+1)) (by omega) (by omega) (by omega)
  refine ⟨_,y,Slant.bare s w.f w.q0 w.a0 w.mid (flipCount (by omega) (by omega) y e)
    (j:=j) ⟨p.1,p.2.1,⟨p.2.2.1,by unfold D;omega⟩,fun t z l b=>p.2.2.2 _ z l b.1⟩ l
    (by omega) (fun i l u=>⟨v.q s g (by omega) u,by unfold D;omega⟩) w.miss ?_⟩
  intro z h;apply Nat.le_of_not_gt;intro d
  have :=g.cap z h.1 d;exact h.2 (by unfold D;omega)

theorem FirstY.clearQ (s : Bounds a c k m) (g : Shape a c k m P) (v : FirstY a k t P)
    (e : hs a P%2=1) (p : Head a t P) (none : ¬P (3*a+(k+(t+1)))) :
    ∃ y,P y ∧ Loss a c off (cut a c P y) := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w;have :=v.limit s g;have :=v.pos
  have :=p.even
  have w:=g.keep s (x:=3*a+t) (by omega) (by omega) (by omega)
  refine ⟨_,p.live,Slant.bare s w.f w.q0 w.a0 w.mid (flipCount (by omega) (by omega) p.live e)
    (j:=t+1) ⟨by omega,by omega,⟨v.q s g (by omega) (by omega),by unfold D;omega⟩,?_⟩
    (by omega) (by omega) (fun i l u=>⟨v.q s g (by omega) u,by unfold D;omega⟩) w.miss ?_⟩
  · intro i l u h
    by_cases z : i=t
    · subst i;exact h.2 (.inl rfl)
    exact p.holes _ l (by omega) h.1
  intro z h;apply Nat.le_of_not_gt;intro d
  have :=g.cap z h.1 d;have w:=h.2;unfold D at w
  exact none (ZeroRead.below s g.f h.1 (by unfold D;omega) (by omega))

#print axioms FirstY.clearQ
end
end Screen.DuoPass.FifthHigh.Slant
