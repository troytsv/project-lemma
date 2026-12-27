import ZeroPassLayer
namespace Screen.DuoPass.FifthHigh.ZeroRead
open Interval Layers Current.Wide.Arch Current.Wide.Arch.Profile Current.Wide.Arch.CrestRead Current.Wide.Arch.CrestPass
open Screen.Coast Screen.Coast.Narrow
noncomputable section
variable {a c k n m i j r x y z t b s u v : Nat} {P Q W : Board}
set_option maxHeartbeats 3800000
set_option maxRecDepth 5000

theorem Layer.floor (s : Bounds a c k m) (g : Layer a c k m P)
    (q1 : ¬P (3*a+1)) (same : P (4*a) ↔ P (3*a+(k+m))) (b : x≤3*a) :
    ¬goodAt a c off P x := by
  have :=s.l;have :=s.w;have :=s.offset;have :=s.sum
  by_cases e : x=3*a
  · subst x
    refine (CoastPass.zero s.toSize s.e (b:=3*a+1) ⟨g.f.toReady,?_⟩ (by omega)).reject
    intro y l v;by_cases u : y<3*a
    · exact g.f.haveAt _ l u
    rw [show y=3*a by omega];exact g.q0
  by_cases z : x=3*a-1
  · subst x;exact endGuard s g.f g.q0 q1 g.mid g.cap g.h g.ev same
  by_cases v : 2*a+k+2≤x
  · rw [show x=2*a+(k+(x-(2*a+k))) by omega]
    exact Narrow.Interior.low s g.f g.q0 q1 (g.mid _ (by omega) (by omega))
      (by omega) (by omega)
  let R : Board:=fun y=>P y ∧ y≤4*a
  have f : Room a c (3*a) R := by
    refine ⟨⟨⟨fun _ p=>g.f.ok.1 _ p.1,?_⟩,fun y l u=>⟨g.f.gen y l u,by omega⟩⟩,
      fun y l u=>⟨g.f.haveAt y l u,by omega⟩⟩
    exact fun y p t d i r=>⟨g.f.ok.2 _ p.1 _ d i r,by have :=p.2;omega⟩
  have w : Loss a c off R := by
    refine Narrow.bareAny s f ⟨g.q0,by omega⟩ (fun _ p=>p.2) (.inr ?_) ?_
      ⟨k,by omega,by omega,g.mid _ (by omega) (by omega),by omega⟩
    · unfold R;rw [Nat.add_assoc,propext same];exact and_congr_right (fun _=>by omega)
    rw [popEq (Q:=CrestPass.hole a P)]
    · exact g.h
    intro z _ u;exact not_congr (and_iff_left (by omega))
  have d : cut a c R x=cut a c P x := by
    funext y;apply propext;refine ⟨fun t=>⟨t.1.1,t.2⟩,fun t=>⟨⟨t.1,?_⟩,t.2⟩⟩
    have :=g.cap y t.1;have :=t.2;unfold D at this;omega
  exact fun t=>(Interval.recursion.mp w).2 ⟨x,⟨t.1,by omega⟩,by rw [d];exact t.2⟩

theorem Layer.ends (s : Bounds a c k m) (g : Layer a c k m P)
    (l : 4*a-1≤x) (u : x≤4*a) (p : P x)
    (r : 4*a-1≤y) (v : y≤4*a) (q : P y) (d : x≠y) (ym : ¬P (4*a+(k+m))) :
    Layer a c k m (duo a c P x y) := by
  have :=s.sum;have :=s.offset;have :=s.w;have :=s.l
  refine ⟨holdDuo s g.f (by omega) (by omega),
    ⟨⟨g.q0,by unfold D;omega⟩,by unfold D;omega⟩,
    fun i l t=>⟨⟨g.mid _ l t,by unfold D;omega⟩,by unfold D;omega⟩,
    fun z p w=>g.cap _ p.1.1 w,Narrow.two (by omega) u (by omega) v p q d g.h c,?_⟩
  rw [popEq (Q:=P)]
  · exact g.ev
  intro z l u;rw [duo_eq];refine and_iff_left_of_imp fun w=>?_
  have : z≠4*a+(k+m) := by rintro rfl;exact ym w
  unfold Gone D;omega

#print axioms Layer.floor
#print axioms Layer.ends

end
end Screen.DuoPass.FifthHigh.ZeroRead
