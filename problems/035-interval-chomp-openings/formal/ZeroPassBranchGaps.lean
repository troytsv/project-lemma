import ZeroPassTiltFinal
import CrestPassShearOdd
import ForkDrySplit
namespace Screen.DuoPass.FifthHigh.Shear
open Interval Layers Current.Wide.Arch Current.Wide.Arch.Profile Current.Wide.Arch.CrestRead Current.Wide.Arch.CrestPass
open Screen.Coast Screen.Coast.Narrow
noncomputable section
variable {a c k n m i j r x y z t b u v : Nat} {P Q W : Board}
set_option maxHeartbeats 3800000
set_option maxRecDepth 5000

theorem fromLast (s : Bounds a c k m) (d : Slant.Last a c k m) : Odd a c k m := by
  intro P f q b w mid a0 miss cap e o
  refine Slant.Main.loss s ⟨⟨f,q,b,mid,a0,miss,cap⟩,e,o,2,rfl,by omega,w,?_⟩ d
  intro z l u;rw [show z=1 by omega];exact b

structure Gaps (a c k m j : Nat) (P : Board) : Prop where
  l : 4≤j
  u : j≤m-3
  f : Room a c (3*a) P
  q : ∀ i,i≤a → (P (3*a+i) ↔ i≠j ∧ i≠k+m)
  cap : ∀ z,P z → 4*a<z → z<4*a+j ∨ 4*a+k+j<z ∧ z<5*a-1
  left : pop P (4*a+1) (4*a+j)%2=0
  right : pop P (4*a+k+j+1) (5*a-1)%2=0

variable (s : Bounds a c k m) (h : Gaps a c k m j P)
include s h

theorem Gaps.holes : hs a P%2=0 := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w;have :=h.l;have :=h.u
  unfold hs
  rw [Rim.popAdd _ (j:=2) (by omega) (by omega),
    pop0 (l:=1) (r:=2) (by intro z l u p;exact p ((h.q _ (by omega)).mpr (by omega))),
    CrestPass.countTwo (i:=j) (x:=k+m) (by omega) (by omega) (by omega) (by omega) (by omega)]
  intro z l u
  rw [CrestPass.hole,h.q _ (by omega)]
  omega

theorem Gaps.one (d : Odd a c k m) (l : 2≤i) (u : i<j) :
    Answer a c P (3*a+i) (3*a+1) := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w;have :=h.l;have :=h.u
  let R:=duo a c P (3*a+i) (3*a+1)
  refine ⟨(h.q _ (by omega)).mpr (by omega),⟨(h.q 1 (by omega)).mpr (by omega),
    by unfold D;omega⟩, Pad.loss (P:=R) s ⟨h.l,h.u,l,u,ZeroRead.holdDuo s h.f
    (by omega) (by omega),?_,?_,?_⟩ d⟩
  · intro z v;unfold R;rw [duo_eq,h.q z v];unfold Gone D;omega
  · intro z p v;have :=h.cap z p.1.1 v;have w:=p.2;unfold D at w;omega
  rw [popEq (Q:=P)]
  · exact h.right
  intro z l u;unfold R;rw [duo_eq];apply and_iff_left;unfold Gone D;omega

#print axioms Gaps.one
end
end Screen.DuoPass.FifthHigh.Shear
