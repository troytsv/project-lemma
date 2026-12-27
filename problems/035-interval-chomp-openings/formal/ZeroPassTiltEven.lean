import ZeroPassTiltChoose
namespace Screen.DuoPass.FifthHigh.Slant
open Interval Layers Current.Wide.Arch Current.Wide.Arch.Profile Current.Wide.Arch.CrestRead Current.Wide.Arch.CrestPass
open Screen.Coast Screen.Coast.Narrow
noncomputable section
variable {a c k n m i j r x y z t b u v : Nat} {P Q W : Board}
set_option maxHeartbeats 3800000
set_option maxRecDepth 5000

open ZeroRead

theorem Main.middle (s : Bounds a c k m) (g : Main a c k m P)
    (l : 3*a+m<x) (u : x≤3*a+k) (p : P x) : Answer a c P x (4*a) := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w
  let R := duo a c P x (4*a)
  refine ⟨p,⟨g.a0,by unfold D;omega⟩,Narrow.bareAny (P:=R) s
    (holdDuo s g.f (by omega) (by omega))
    ⟨⟨g.q0,by unfold D;omega⟩,by unfold D;omega⟩ ?_ (.inr ?_)
    (Narrow.two (by omega) (by omega) (by omega) (by omega) p g.a0 (by omega) g.even c) ?_⟩
  · intro z b;apply Nat.le_of_not_gt;intro d
    have :=g.cap z b.1.1 d;exact b.1.2 (by unfold D;omega)
  · exact iff_of_false (fun p=>p.2 (.inl rfl)) (fun p=>g.miss m (by omega)
      (by omega) (by rw [←Nat.add_assoc];exact p.1.1))
  obtain ⟨z,l,u,q⟩ : ∃ z, m<z ∧ z≤k ∧ x≠3*a+z :=
    ⟨if x=3*a+k then k-1 else k, by split <;> omega⟩
  exact ⟨z,l,u,⟨g.mid z l u,by unfold D;omega⟩,by unfold D;omega⟩

theorem Shape.finish (s : Bounds a c k m) (g : Shape a c k m P)
    (e : hs a P%2=1) (o : ys a k P%2=0) :
    Loss a c off (cut a c P (4*a)) := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w
  refine paired (P:=cut a c P (4*a)) s
    ⟨g.f.toReady.keep s.toSize (by omega),fun y l u=>⟨g.f.haveAt y l u,by unfold D;omega⟩⟩
    ⟨g.q0,by unfold D;omega⟩ (fun p=>g.q1 p.1)
    (fun i l u=>⟨g.mid i l u,by unfold D;omega⟩) ?_
    (flipCount (by omega) (by omega) g.a0 e) ?_
    (iff_of_false (fun p=>p.2 (.inl rfl)) (fun p=>g.miss m (by omega) (by omega) p.1)) ?_
  · intro z p h;have :=g.cap z p.1 h;omega
  · rw [popEq (Q:=P)];exact o
    intro y l u;unfold cut;apply and_iff_left;unfold D;omega
  intro z;have :=g.cap _ z.1 (by omega);omega

#print axioms Main.middle
#print axioms Shape.finish
end
end Screen.DuoPass.FifthHigh.Slant
