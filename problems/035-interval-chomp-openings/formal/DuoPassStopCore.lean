import DuoPassYJoin
import CoastPassIslandFinal
namespace Screen.DuoPass.Stop
open Interval Current.Wide.Arch Current.Wide.Arch.CrestPass
open Current.Wide.Arch.Profile Current.Wide.Arch.CrestRead
noncomputable section
variable {a c k m i j x y t s b r z u v : Nat} {P Q W : Board}
set_option maxRecDepth 5000
set_option maxHeartbeats 2400000
open Screen.Coast Layers

structure Small (a c k m : Nat) (P : Board) : Prop where
  f : Room a c (3*a) P
  low : P (3*a)
  one : P (3*a+1)
  two : ¬P (3*a+2)
  hi : ∀ z, m<z → z≤a → P (3*a+z)
  x : P (4*a+1)
  b : P (5*a)
  cap : ∀ z,P z → z≤4*a+1 ∨ z=5*a
  d : pop (CrestPass.hole a P) 1 (a+1)%2=1

theorem Small.middle (s : Bounds a c k m) (h : Small a c k m P)
    (p : P x) (l : 3*a+m<x) (u : x≤4*a) : Answer a c P x (4*a+1) := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w
  let R:=duo a c P x (4*a+1)
  refine ⟨p,⟨h.x,by unfold D;omega⟩,Narrow.bare (P:=R) s
    (kept s.toSize h.f (by omega) (by omega))
    ⟨⟨h.low,by unfold D;omega⟩,by unfold D;omega⟩ ?_
    (.inl ⟨⟨h.one,by unfold D;omega⟩,by unfold D;omega⟩) ?_ ?_⟩
  · intro z q;have :=h.cap z q.1.1;have :=q.1.2;have :=q.2;unfold D at *;omega
  · rw [popEq (Q:=CrestPass.hole a (cut a c P x)) (by
        intro z l u;exact not_congr (and_iff_left (by unfold D;omega))),
      ← Narrow.toggle (by omega) u p c]
    have :=h.d;omega
  apply maxTwo (i:=x-3*a) (j:=x-3*a)
  intro z l u p
  by_cases b : z=x-3*a
  · exact .inl b
  exact False.elim (p ⟨⟨h.hi z l (by omega),by unfold D;omega⟩,by unfold D;omega⟩)

theorem Small.left (s : Bounds a c k m) (h : Small a c k m P) :
    Answer a c P (3*a+1) (5*a) := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w
  let R:=duo a c P (3*a+1) (5*a)
  refine ⟨h.one,⟨h.b,by unfold D;omega⟩,Narrow.bare (P:=R) s
    (kept s.toSize h.f (by omega) (by omega))
    ⟨⟨h.low,by unfold D;omega⟩,by unfold D;omega⟩ ?_ (.inr ?_) ?_ ?_⟩
  · intro z q;have :=h.cap z q.1.1;have :=q.1.2;have :=q.2;unfold D at *;omega
  · have hi:=h.hi a (by omega) (by omega)
    rw [show 3*a+a=4*a by omega] at hi
    exact iff_of_true ⟨⟨hi,by unfold D;omega⟩,by unfold D;omega⟩
      ⟨⟨by rw [Nat.add_assoc];exact h.hi _ (by omega) (by omega),by unfold D;omega⟩,by unfold D;omega⟩
  · rw [popEq (Q:=CrestPass.hole a (cut a c P (3*a+1))) (by
        intro z l u;exact not_congr (and_iff_left (by unfold D;omega))),
      ← Narrow.toggle (by omega) (by omega) h.one c]
    have :=h.d;omega
  rw [pop0 (by intro z l u p;exact p ⟨⟨h.hi z l (by omega),by unfold D;omega⟩,by unfold D;omega⟩)]
  omega

theorem Small.mate (s : Bounds a c k m) (h : Small a c k m P)
    (l : 3≤i) (u : i≤m) (p : P (3*a+i)) :
    ∃ j,3≤j ∧ j≤m ∧ P (3*a+j) ∧ j≠i := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w;have :=s.e
  have b:=h.d
  rw [Rim.popAdd _ (by omega : 1≤3) (by omega),grow _ (by omega),
    bit1 (show CrestPass.hole a P 2 from h.two),grow _ (by omega),
    bit0 (show ¬CrestPass.hole a P 1 from fun v=>v h.one),pop0 (by intros;omega),
    Rim.popAdd _ (by omega : 3≤m+1) (by omega),
    pop0 (l:=m+1) (by intro z l u p;exact p (h.hi z l (by omega)))] at b
  have t : pop (CrestPass.hole a P) 3 (m+1) + pop (fun j=>P (3*a+j)) 3 (m+1)=m+1-3 :=
    Narrow.sumPop (fun j=>P (3*a+j)) 3 (m+1)
  obtain ⟨j,l,u,p,d⟩:=popOther (P:=fun j=>P (3*a+j)) l (by omega : i<m+1) p (by omega)
  exact ⟨j,l,by omega,p,by omega⟩

#print axioms Small.mate
end
end Screen.DuoPass.Stop
