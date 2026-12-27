import FanFifthRowsSync
import EdgeFifthShift
import ZeroPassLift
import DuoPassStop
import CrossRimDone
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
structure Crown (a c k m : Nat) (P : Board) : Prop where
  f : Room a c (3*a) P
  low : P (3*a)
  head : P (3*a+1)
  hi : ∀ z,m<z → z≤a → P (3*a+z)
  tip : P (4*a+1)
  top : P (5*a)
  cap : ∀ z,P z → z≤4*a+1 ∨ (4*a+3≤z ∧ z≤4*a+m) ∨ 4*a+k+3≤z ∧ z≤5*a
  hole : hs a P%2=1
  side : pop P (4*a+1) (4*a+m+1)%2=1
  high : ys a k P%2=0

namespace Crown
variable (s : Bounds a c k m) (h : Crown a c k m P)
include s h

theorem cross (p : P x) (l : 4*a<x) (u : x≤4*a+m) :
    Answer a c P x (3*a+(m+1)) := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w
  let R:=duo a c P x (3*a+(m+1))
  have b:=h.hi (m+1) (by omega) (by omega)
  have q : cut a c P x (3*a+(m+1)):=⟨b,by unfold D;omega⟩
  refine ⟨p,q,Narrow.xMatch (P:=R) s (kept s.toSize h.f (by omega) (by omega))
    ⟨⟨h.low,by unfold D;omega⟩,by unfold D;omega⟩
    ⟨⟨h.head,by unfold D;omega⟩,by unfold D;omega⟩ ?_ ?_ ?_ ?_ ?_⟩
  · have high:=h.hi a (by omega) (by omega)
    rw [show 3*a+a=4*a by omega] at high
    exact iff_of_true ⟨⟨high,by unfold D;omega⟩,by unfold D;omega⟩
      ⟨⟨by rw [Nat.add_assoc];exact h.hi _ (by omega) (by omega),by unfold D;omega⟩,by unfold D;omega⟩
  · intro z v;have :=h.cap _ v.1.1;have :=v.2;unfold D at this;omega
  · have d:=popDrop (Q:=R) (by omega : 4*a+1≤x) (by omega : x<4*a+m+1) p (by
      intro z l u;unfold R;rw [duo_eq];apply and_congr_right;intro _;unfold Gone D;omega)
    have :=h.side;omega
  · unfold R duo
    rw [←Narrow.toggle (by omega) (by omega) q c,popEq (Q:=CrestPass.hole a P)
      (by intro z l u;exact not_congr (and_iff_left (by unfold D;omega)))]
    have :=h.hole;unfold hs at this;omega
  rw [popSingle (x:=m+1) (by omega) (by omega)
       (show CrestPass.hole a R (m+1) from fun z=>z.2 (.inl rfl))]
  · omega
  intro z l u v;apply Classical.byContradiction;intro t
  exact v ⟨⟨h.hi _ l (by omega),by unfold D;omega⟩,by unfold D;omega⟩

theorem clear (p : P x) (l : 3*a+m<x) (u : x≤4*a)
    (e : ys a k (cut a c P x)%2=0) : Answer a c P x (4*a+1) := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w
  let R:=duo a c P x (4*a+1)
  have g : Room a c (3*a) R := kept s.toSize h.f (by omega) (by omega)
  have q0 : R (3*a):=⟨⟨h.low,by unfold D;omega⟩,by unfold D;omega⟩
  have q1 : R (3*a+1):=⟨⟨h.head,by unfold D;omega⟩,by unfold D;omega⟩
  have d : hs a R%2=0:=by
    unfold hs R duo
    rw [popEq (Q:=CrestPass.hole a (cut a c P x))
        (by intro z l u;exact not_congr (and_iff_left (by unfold D;omega))),
        ←Narrow.toggle (by omega) u p c]
    have :=h.hole;unfold hs at this;omega
  have o : pop R (4*a+2) (4*a+m+1)%2=0:=by
    have b:=h.side
    rw [Rim.popAdd _ (j:=4*a+2) (by omega) (by omega),grow _ (i:=4*a+1) (by omega),
      bit1 h.tip,pop0 (by intros;omega)] at b
    rw [popEq (Q:=P) (by intro z l u;unfold R;rw [duo_eq];exact and_iff_left (by unfold Gone D;omega))]
    omega
  refine ⟨p,⟨h.tip,by unfold D;omega⟩,?_⟩
  by_cases b : x≤3*a+k
  · refine Narrow.xEven s g q0 q1 ?_ o d ?_
    · intro z v;have :=h.cap _ v.1.1;have :=v.1.2;have :=v.2;unfold D at *;omega
    apply maxTwo (i:=x-3*a) (j:=x-3*a)
    intro z l u v;by_cases r:z=x-3*a
    · exact .inl r
    exact False.elim (v ⟨⟨h.hi _ l (by omega),by unfold D;omega⟩,by unfold D;omega⟩)
  refine Narrow.bothFree s (FifthHigh.pureY s) g q0 q1 ?_ o ?_ d
    (fun z l u=>⟨⟨h.hi _ l (by omega),by unfold D;omega⟩,by unfold D;omega⟩) ?_
  · intro z v;have :=h.cap _ v.1.1;have :=v.1.2;have :=v.2;unfold D at *;omega
  · rw [popEq (Q:=cut a c P x) (by intro z l u;exact and_iff_left (by unfold D;omega))]
    exact e
  have t:=h.hole;unfold hs at t
  obtain ⟨z,l',u',v⟩:=popPoint (P:=CrestPass.hole a P) (l:=1) (r:=a+1) (by omega)
  have : z≠1:=fun r=>v (by rw [r];exact h.head)
  have : z≤m:=Nat.le_of_not_gt fun r=>v (h.hi _ r (by omega))
  exact ⟨z,by omega,this,fun q=>v q.1.1⟩
#print axioms clear
end Crown
end
end Screen.DuoPass.FanFifth
