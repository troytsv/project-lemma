import FanFifthRowsShort
import EdgeFifthShift
namespace Screen.DuoPass.FanFifth
open Interval Current.Wide.Arch
noncomputable section
variable {a c r m i j k u v x y : Nat} {P Q : Board}

open Coast
set_option maxHeartbeats 1200000
set_option maxRecDepth 5000

open Current.Wide.Arch.Profile Current.Wide.Arch.CrestRead Current.Wide.Arch.CrestPass
open EdgeFifth.Solo
open FifthHigh FifthHigh.ZeroRead
structure Wet (a c k m i : Nat) (P : Board) : Prop where
  f : Room a c (3*a) P
  l : 3≤i
  u : i≤m
  q : ∀ z,z≤a → (P (3*a+z) ↔ z≠i)
  one : P (4*a+1)
  cap : ∀ z,P z → 4*a+1<z → (4*a+3≤z ∧ z<4*a+i) ∨ (4*a+k+i<z ∧ z≤5*a)
  left : pop P (4*a+1) (4*a+i)%2=1
  right : pop P (4*a+k+i+1) (5*a+1)%2=1
  b : P (5*a)

namespace Wet
variable (s : Bounds a c k m) (h : Wet a c k m i P)
include s h

theorem crown : Crown a c k m P := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w;have :=h.l;have :=h.u
  refine ⟨h.f,(h.q 0 (by omega)).mpr (by omega),(h.q 1 (by omega)).mpr (by omega),
    fun z l u=>(h.q z u).mpr (by omega),h.one,h.b,?_,?_,?_,?_⟩
  · intro z p;have :=h.cap z p;omega
  · unfold hs
    rw [popSingle (x:=i) (by omega) (by omega)
      (show CrestPass.hole a P i from fun p=>(h.q i (by omega)).mp p rfl)]
    intro z l u p;exact Classical.byContradiction fun d=>p ((h.q z (by omega)).mpr d)
  · rw [Rim.popAdd _ (j:=4*a+i) (by omega) (by omega),pop0 (l:=4*a+i)
      (by intro z l u p;have :=h.cap z p (by omega);omega)]
    exact h.left
  have e:=h.right
  rw [grow _ (by omega),bit1 h.b] at e
  unfold ys
  rw [Rim.popAdd _ (j:=4*a+k+i+1) (by omega) (by omega),pop0 (r:=4*a+k+i+1)
      (by intro z l u p;have :=h.cap z p (by omega);omega)]
  omega

theorem head (v : P y) (l : 4*a+k<y) (u : y≤5*a) : Answer a c P (3*a+1) y := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w;have :=h.l;have :=h.u
  have :=h.cap _ v (by omega)
  let R:=duo a c P (3*a+1) y
  refine ⟨(h.q 1 (by omega)).mpr (by omega),⟨v,by unfold D;omega⟩,
    Cross.RimRow.loss (P:=R) s ⟨kept s.toSize h.f (by omega) (by omega),
      by omega,h.u,?_,?_,?_⟩⟩
  · intro t b;unfold R duo cut D;rw [h.q _ b];omega
  · intro z p
    by_cases b:z≤4*a+1
    · have :=p.1.2;unfold D at this;omega
    have :=h.cap z p.1.1 (by omega);have :=p.1.2;unfold D at this;omega
  have d:=popDrop (Q:=R) (by omega : 4*a+k+i+1≤y) (by omega : y<5*a+1) v (by
    intro z l u;unfold R;rw [duo_eq];apply and_congr_right;intro _;unfold Gone D;omega)
  have :=h.right;omega

theorem late (l : i<j) (u : j<m) (p : P (3*a+j)) :
    Answer a c P (3*a+j) (3*a+m) := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w;have :=h.l;have :=h.u
  have g:=h.crown s
  let R:=duo a c P (3*a+j) (3*a+m)
  have v:cut a c P (3*a+j) (3*a+m):=⟨(h.q m (by omega)).mpr (by omega),by unfold D;omega⟩
  have cap (z) (p:R z) : z≤4*a+m ∨ z=5*a := by
    have :=g.cap _ p.1.1;have :=p.2;unfold D at this;omega
  refine ⟨p,v,Crown.short (P:=R) s ⟨kept s.toSize h.f (by omega) (by omega),
    ⟨⟨g.low,by unfold D;omega⟩,by unfold D;omega⟩,
    ⟨⟨g.head,by unfold D;omega⟩,by unfold D;omega⟩,
    fun z l u=>⟨⟨g.hi _ l u,by unfold D;omega⟩,by unfold D;omega⟩,
    ⟨⟨h.one,by unfold D;omega⟩,by unfold D;omega⟩,⟨⟨h.b,by unfold D;omega⟩,by unfold D;omega⟩,
    fun _ p=>g.cap _ p.1.1,?_,?_,?_⟩
    ⟨⟨(h.q 2 (by omega)).mpr (by omega),by unfold D;omega⟩,by unfold D;omega⟩ cap⟩
  · unfold hs R duo
    rw [←Narrow.toggle (by omega) (by omega) v c,←Narrow.toggle (by omega) (by omega) p c]
    have :=g.hole;unfold hs at this;omega
  · rw [popEq (Q:=P) (by
      intro z l u;unfold R;rw [duo_eq];apply and_iff_left_of_imp;intro v
      have :=h.cap _ v;unfold Gone D;omega)]
    exact g.side
  unfold ys;rw [pop0 (by intro z l u p;have :=cap _ p;omega)]
#print axioms late
end Wet
end
end Screen.DuoPass.FanFifth
