import CoastPassPArc
namespace Screen.Coast
open Interval Layers Current.Wide.Arch
open Current.Wide.Arch.Profile Current.Wide.Arch.CrestRead Current.Wide.Arch.CrestPass
noncomputable section
variable {a c k n i j r x y z t b v : Nat} {P Q R : Board}
set_option maxHeartbeats 2400000
set_option maxRecDepth 5000
namespace Beach
open Narrow

structure Split (a c k n i : Nat) (P:Board) : Prop where
  f:Room a c (3*a) P
  idx:3≤i ∧ i≤n
  q0:P (3*a)
  q1:P (3*a+1)
  q2:P (3*a+2)
  v:∀ j,n<j → j≤k → P (3*a+j)
  sync:P (4*a) ↔ P (3*a+(k+n))
  cap:∀ z,P z → z≤4*a ∨ 4*a<z ∧ z<4*a+i ∨ 4*a+k+i<z ∧ z<4*a+k+n
  debt:Narrow.even a P
  ex:pop P (4*a+1) (4*a+n+1)%2=0
  ey:pop P (4*a+k+1) (5*a)%2=0

variable (s:Bounds a c k n) (h:Split a c k n i P)
include s h

theorem Split.low (l:2≤x) (u:x≤i) (p:P (3*a+x)) :
    Answer a c P (3*a+x) (3*a+1) := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w;have :=s.e
  have :=h.idx
  let R:=duo a c P (3*a+x) (3*a+1)
  have eq (z) (g:z≤a) : R (3*a+z) ↔ P (3*a+z) ∧ z≠x ∧ z≠1 := by
    simp only [R,duo,cut,D,and_assoc];exact and_congr_right fun _=>by omega
  refine ⟨p,⟨h.q1,by unfold D;omega⟩,DuoPass.FifthHigh.paired (P:=R) s
    (CrestPass.kept s.toSize h.f (by omega) (by omega))
    ((eq 0 (by omega)).mpr ⟨h.q0,by omega⟩) (fun q=>q.2 (.inl rfl))
    (fun z l u=>(eq z (by omega)).mpr ⟨h.v z l u,by omega⟩) ?_
    (Narrow.two (by omega) (by omega) (by omega) (by omega) p h.q1 (by omega) h.debt c) ?_ ?_ ?_⟩
  · intro z v l;have :=h.cap z v.1.1;have :=v.2;unfold D at this;omega
  · rw [popEq (Q:=P)]
    · exact h.ey
    intro z l u
    exact ⟨fun q=>q.1.1,fun q=>by have :=h.cap _ q;exact ⟨⟨q,by unfold D;omega⟩,by unfold D;omega⟩⟩
  · rw [show 4*a=3*a+a by omega,eq _ (by omega),eq _ (by omega),
      and_iff_left (by omega),and_iff_left (by omega),←show 4*a=3*a+a by omega];exact h.sync
  intro q;have :=h.cap _ q.1.1;omega

theorem Split.high (l:i<x) (u:x<k+n) (p:P (3*a+x)) :
    ¬Loss a c off (cut a c P (3*a+x)) := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w;have :=s.e
  have :=h.idx
  obtain ⟨y,m,v,d⟩ : ∃ y,n<y ∧ y≤k ∧ y≠x:=by
    by_cases z:x=n+1
    · exact ⟨n+2,by omega⟩
    exact ⟨n+1,by omega⟩
  let R:=duo a c P (3*a+x) (3*a+y)
  have eq (z) (g:z≤a) : R (3*a+z) ↔ P (3*a+z) ∧ z≠x ∧ z≠y := by
    simp only [R,duo,cut,D,and_assoc];exact and_congr_right fun _=>by omega
  have py:=h.v y m v
  intro t
  apply (recursion.mp t).2
  refine ⟨_,⟨py,by unfold D;omega⟩,xMatch (P:=R) s
    (CrestPass.kept s.toSize h.f (by omega) (by omega))
    ((eq 0 (by omega)).mpr ⟨h.q0,by omega⟩) ((eq _ (by omega)).mpr ⟨h.q1,by omega⟩)
    ?_ ?_ ?_ (Narrow.two (by omega) (by omega) (by omega) (by omega) p py (by omega) h.debt c) ?_⟩
  · rw [show 4*a=3*a+a by omega,Nat.add_assoc (3*a) k n,eq _ (by omega),eq _ (by omega),
      and_iff_left (by omega),and_iff_left (by omega),←show 4*a=3*a+a by omega];exact h.sync
  · intro z h';have :=h.cap z h'.1.1;have :=h'.2;unfold D at this;omega
  · rw [popEq (Q:=P)]
    · exact h.ex
    intro z l u
    exact ⟨fun q=>q.1.1,fun q=>by have :=h.cap _ q;exact ⟨⟨q,by unfold D;omega⟩,by unfold D;omega⟩⟩
  apply maxTwo (i:=x) (j:=y)
  intro z l u w
  unfold CrestPass.hole at w
  rw [eq _ (by omega),and_iff_right (h.v _ l (by omega))] at w;omega

#print axioms Split.low
#print axioms Split.high
end Beach
end
end Screen.Coast
