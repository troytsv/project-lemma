import CoastPassLightHit
namespace Screen.DuoPass.Y.Jump
open Interval Current.Wide.Arch Screen.Coast Screen.Coast.Narrow
open Current.Wide.Arch.Profile Current.Wide.Arch.CrestRead Current.Wide.Arch.CrestPass
noncomputable section
variable {a c k m i j r x y z t b : Nat} {P Q W : Board}
set_option maxHeartbeats 3000000
set_option maxRecDepth 4000

theorem Foam.step (s : Bounds a c k m) (h : Foam a c k m j P)
    (x y : Nat) (p : P x) (q : P y) (d : x≠y)
    (atRow : (4*a<x ∧ 4*a<y) ∨
      (4*a-1≤x ∧ x≤4*a ∧ 4*a-1≤y ∧ y≤4*a ∧ ¬P (4*a+k+m) ∧
       ∃ i, j<i ∧ i<m ∧ P (4*a+k+i))) :
    Foam a c k m j (duo a c P x y) := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w;have :=s.e
  have :=h.frame.lower;have :=h.frame.upper;have :=h.frame.odd
  have :=h.cap _ p;have :=h.cap _ q
  have lx : 4*a-1≤x := atRow.elim (fun g=>by have :=g.1;omega) (fun g=>g.1)
  have ly : 4*a-1≤y := atRow.elim (fun g=>by have :=g.2;omega) (fun g=>g.2.2.1)
  have w (z) (b : z<4*a-1) : duo a c P x y z ↔ P z :=
    ⟨fun p=>p.1.1,fun a' =>⟨⟨a',by unfold D;omega⟩,by unfold D;omega⟩⟩
  refine ⟨CrestPass.kept s.toSize h.f (by omega) (by omega),(w _ (by omega)).mpr h.q0,
    fun t=>h.q1 t.1.1,fun z t=>h.cap _ t.1.1,⟨h.frame.lower,h.frame.upper,h.frame.odd,
      (w _ (by omega)).mpr h.frame.q2,fun t=>h.frame.miss t.1.1,
      (w _ (by omega)).mpr h.frame.nextP,?_,?_,fun z b d=>(w _ (by omega)).mpr (h.frame.mid _ b d)⟩,
    ?_,?_⟩
  · intro z b r e ne
    rw [w _ (by omega),w _ (by omega),h.frame.lo _ b r e ne]
  · intro z b r e
    by_cases g : z=m
    · rcases atRow with high|edge
      · have w (z) (b : z≤4*a) : duo a c P x y z ↔ P z :=
          ⟨fun p=>p.1.1,fun a' =>⟨⟨a',by unfold D;omega⟩,by unfold D;omega⟩⟩
        rw [w _ (by omega),w _ (by omega),h.frame.hi _ b r e]
      rw [duo_eq,duo_eq];unfold Gone D;omega
    rw [w _ (by omega),w _ (by omega),h.frame.hi _ b r e]
  · rcases atRow with high|edge
    · obtain ⟨i,b,r,t⟩:=h.arc
      exact ⟨i,b,r,fun z l u=>⟨⟨t _ l u,by unfold D;omega⟩,by unfold D;omega⟩⟩
    obtain ⟨i,b,r,t⟩:=edge.2.2.2.2.2
    exact ⟨i,b,by omega,fun z l u=>(w _ (by omega)).mpr (h.restore s i b (by omega) t z l u)⟩
  rcases atRow with high|edge
  · obtain ⟨_,_,g⟩:=upperPair (a:=a) high.1 (by omega) high.2 (by omega) p q d c
    have :=g (4*a+k+3) (5*a) (by omega) (by omega) (by omega) (by omega) (by omega)
    have :=h.ev;omega
  rw [popEq (Q:=P)]
  · exact h.ev
  intro z b r
  rw [duo_eq];unfold Gone D
  exact and_iff_left_of_imp (fun t=>by
    have : z≠4*a+k+m := fun g=>edge.2.2.2.2.1 (g ▸ t)
    omega)

#print axioms Foam.step
end
end Screen.DuoPass.Y.Jump
