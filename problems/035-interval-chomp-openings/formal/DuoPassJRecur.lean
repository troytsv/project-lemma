import DuoPassJState
namespace Screen.DuoPass.Y.Jump
open Interval Current.Wide.Arch Current.Wide.Arch.CrestPass
open Current.Wide.Arch.Profile Current.Wide.Arch.CrestRead
noncomputable section
variable {a c k m i j x y t s b : Nat} {P Q : Board}
set_option maxRecDepth 5000
set_option maxHeartbeats 1200000

open Screen.Coast Cycle
variable {r z u v : Nat} {W : Board}

def Reply (a c k m j x : Nat) (P : Board) :=
    ∃ y, cut a c P (3*a+x) (3*a+y) ∧
    (Loss a c off (duo a c P (3*a+x) (3*a+y)) ∨
     (∃ t, Position a c k m j t (duo a c P (3*a+x) (3*a+y))) ∧
        block a (duo a c P (3*a+x) (3*a+y))<block a P)

theorem Position.fresh (s : Bounds a c k m) (g : Position a c k m j t P)
    (l : 3≤x) (u : x≤a) (l' : 3≤y) (u' : y≤a)
    (px : P (3*a+x)) (py : cut a c P (3*a+x) (3*a+y))
    (d : Close x y ∨ (j+1<x ∧ j+1<y))
    (n : x≠j+1) (n' : y≠j+1)
    (o : pop (duo a c P (3*a+x) (3*a+y)) (4*a+k+3) (5*a)%2=1)
    (v : Layout a k m j (duo a c P (3*a+x) (3*a+y))) :
    Reply a c k m j x P := by
  have :=s.sum;have :=s.offset;have :=s.w;have :=s.l;have :=s.e;have :=s.odd
  have :=g.l;have :=g.u;have :=g.o;have :=g.e;have :=g.tl;have :=g.tu

  let R := duo a c P (3*a+x) (3*a+y)
  have diff : x≠y := by intro h;subst x;exact py.2 (.inl rfl)
  have q (z) (a' : 2≤z) (b : z≤a) :
      R (3*a+z) ↔ P (3*a+z) ∧ z≠x ∧ z≠y := by
    unfold R;rw [duo_eq];unfold Gone D;exact and_congr_right fun _=>by omega
  let r := min t (min x y - 1)
  have e : r%2=0 := by unfold r;unfold Close at d;omega
  have e' : r<t ∨ r=t := by unfold r;omega
  refine ⟨y,py,.inr ⟨⟨r,kept s.toSize g.f (by omega) (by omega),g.l,g.u,g.o,e,by unfold r;omega,
    by omega,?_,fun t=>g.miss t.1.1,(q _ (by omega) (by omega)).mpr ⟨g.nextP,by omega⟩,
    ?_,?_,v,?_,o⟩,?_⟩⟩
  · intro z h;unfold r at h
    exact ⟨⟨g.low _ (by omega),by unfold D;omega⟩,by unfold D;omega⟩
  · intro z p;have :=g.top z p.1.1;have :=p.1.2;have :=p.2
    unfold D at *;unfold r;omega
  · intro z b v h;unfold r at v
    exact ⟨⟨g.below _ b (by omega) h,by unfold D;omega⟩,by unfold D;omega⟩
  · rw [dropTwo px py.1 (by omega) u (by omega) u' diff q]
    have :=g.debt;omega
  have :=drop s l u px;have :=drop s l' u' py
  unfold duo;omega

theorem Position.regular (s : Bounds a c k m) (g : Position a c k m j t P)
    (d : Close x y) (a' : Apart k m x) (b' : Apart k m y)
    (nx : x≠j+1) (ny : y≠j+1)
    (w : ∀ z, 4*a+k+3≤z → z<5*a → cut a c P (3*a+x) z → ¬D a c (3*a+y) z)
    (o : pop (cut a c P (3*a+x)) (4*a+k+3) (5*a)%2=1)
    (px : P (3*a+x)) (py : cut a c P (3*a+x) (3*a+y)) :
    Reply a c k m j x P := by
  have :=s.sum;have :=s.offset;have :=s.w;have :=s.l;have :=s.e;have :=s.odd
  have :=g.l;have :=g.u;have :=g.o;have :=g.e;have :=g.tl;have :=g.tu

  have r (j : Nat) := preserve (j:=j) (P:=P) s d a' b'
  unfold Apart at a' b'
  have m' (z : Nat) := pairRemains (z:=z) (P:=P) (x:=x) (y:=y) s (by omega) (by omega) (by omega) (by omega)
  refine g.fresh s (by omega) (by omega) (by omega) (by omega) px py (.inl d) nx ny ?_ ?_
  · rw [popEq (Q:=cut a c P (3*a+x)) (by
      intro z l u; exact ⟨fun t=>t.1,fun t=>⟨t,w z l u t⟩⟩)]
    exact o
  rcases g.lay with h|⟨i,h⟩
  · left
    refine ⟨h.lower,h.upper,h.odd,⟨⟨g.q2,by unfold D;omega⟩,by unfold D;omega⟩,
      fun t=>g.miss t.1.1,(m' _ (by omega) (by omega)).mpr ⟨g.nextP,by omega⟩,
      fun j l u e n=>r _ l (by omega) e (h.lo _ l u e n),?_,?_⟩
    · intro j l u e; rw [Nat.add_assoc (3*a)];apply r _ (by omega) (by omega) (by omega)
      rw [←Nat.add_assoc];exact h.hi _ l u e
    intro z l u; exact (m' _ (by omega) (by omega)).mpr ⟨h.mid _ l u,by omega⟩
  obtain ⟨z,l,u,p⟩ := popPoint (show pop (cut a c P (3*a+x)) (4*a+k+3) (5*a) ≠ 0 by omega)
  have v := h.unique s g l u p.1
  have :=h.lower;have :=h.upper
  have t:=w z l u p;have b:=p.2;unfold D at t b
  right
  refine ⟨i,h.lower,h.upper,h.even,?_,fun d=>h.low d.1.1,fun d=>h.high d.1.1,
    fun j l u e f n=>r _ l (by omega) e (h.lo _ l u e f n),?_,?_⟩
  · intro j l u;exact (m' _ (by omega) (by omega)).mpr ⟨h.band _ l u,by omega⟩
  · intro j l u e f;rw [Nat.add_assoc (3*a)];apply r _ (by omega) (by omega) (by omega)
    rw [←Nat.add_assoc];exact h.hi _ l u e f
  intro e;obtain ⟨y,l,u,o,p⟩:=h.extra e
  exact ⟨y,l,u,o,fun d=>p d.1.1⟩
#print axioms Position.regular

end
end Screen.DuoPass.Y.Jump

