import ForkDryBase
import CoastPassMixed
namespace Screen.DuoPass.Middle
open Interval Layers Current.Wide.Arch Current.Wide.Arch.CrestPass Screen.Coast
open FifthHigh
noncomputable section
variable {a c k m i j x y z u v : Nat} {P Q : Board}
set_option maxRecDepth 5000
set_option maxHeartbeats 1900000


theorem dryEven (s : Bounds a c k m)
    (f : Room a c (3*a) P) (q0 : P (3*a)) (q1 : P (3*a+1))
    (mid : Mid a k m P) (x1 : P (4*a+1)) (d : hs a P%2=1)
    (l : 2≤i) (u : i≤m) (gap : ¬P (3*a+i))
    (cap : ∀ z,P z → 4*a+1<z → (4*a+2≤z ∧ z<4*a+i) ∨ (4*a+k+i<z ∧ z<5*a))
    (e : pop P (4*a+2) (4*a+m+1)%2=0) (o : ys a k P%2=1)
    (v : 2≤j) (w : j<a) (p : P (3*a+j)) (r : ys a k (cut a c P (3*a+j))%2=0) :
    Answer a c P (3*a+j) (4*a+1) := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w;have :=s.e
  have ij : i<j := by
    apply Nat.lt_of_not_ge;intro b
    have eq : ys a k (cut a c P (3*a+j))=ys a k P := by
      apply popEq;intro x l u;apply and_iff_left_of_imp;intro q
      have :=cap _ q (by omega);unfold D;omega
    rw [eq] at r;omega
  let R:=duo a c P (3*a+j) (4*a+1)
  have h : hs a R%2=0 := by
    unfold R duo;rw [FifthHigh.extra (by omega),Dawn.dual s p (by omega) w];omega
  have e' : pop R (4*a+2) (4*a+m+1)%2=0 := by
    rw [popEq (Q:=P) (by
      intro x l u;unfold R;rw [duo_eq];apply and_iff_left_of_imp;intro q
      have :=cap _ q (by omega);unfold Gone D;omega)]
    exact e
  have t:=kept s.toSize f (x:=3*a+j) (y:=4*a+1) (by omega) (by omega)
  have z : R (3*a):=⟨⟨q0,by unfold D;omega⟩,by unfold D;omega⟩
  have b : R (3*a+1):=⟨⟨q1,by unfold D;omega⟩,by unfold D;omega⟩
  have survive (x) (l:m<x) (u:x≤k) (d:x≠j) : R (3*a+x) :=
    ⟨⟨mid _ l u,by unfold D;omega⟩,by unfold D;omega⟩
  refine ⟨p,⟨x1,by unfold D;omega⟩,?_⟩
  by_cases g : m<j ∧ j≤k
  · refine Narrow.xEven (P:=R) s t z b ?_ e' h ?_
    · intro y q;have :=q.1.2;have :=q.2;have :=cap _ q.1.1;unfold D at *;omega
    rw [popSingle (x:=j) (by omega) (by omega) (fun p=>p.1.2 (.inl rfl))
      (by intro j d e p;exact Classical.byContradiction fun n=>p (survive _ (by omega) (by omega) n))]
    omega
  refine Narrow.bothFree (P:=R) s (pureY s) t z b ?_ e' ?_ h
    (fun _ l u=>survive _ l u (by omega)) ⟨i,l,u,fun v=>gap v.1.1⟩
  · intro y q;have :=q.2;have :=cap _ q.1.1;unfold D at *;omega
  rw [popEq (Q:=cut a c P (3*a+j)) (by intro x l u;exact and_iff_left (by unfold D;omega))]
  exact r

theorem Mesh.even (s : Bounds a c k m) (h : Mesh a c k m P) (d : hs a P%2=1)
    (v : 2≤j) (w : j<a) (p : P (3*a+j)) (r : ys a k (cut a c P (3*a+j))%2=0) :
    Answer a c P (3*a+j) (4*a+1) := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w;have :=s.e
  refine dryEven s h.f h.q0 h.q1 (h.mid s) h.x1 d (by omega) (by omega) h.q2 ?_ ?_ h.odd v w p r
  · intro z p l;have :=h.cap _ p l
    apply Or.inr
    refine ⟨?_,this.2⟩
    apply Nat.lt_of_not_ge;intro b
    exact h.q2 (h.link s p (by omega) (by omega))
  rw [pop0 (by intro z l u p;have :=h.cap _ p (by omega);omega)]

#print axioms Mesh.even
end
end Screen.DuoPass.Middle
