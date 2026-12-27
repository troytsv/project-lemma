import ZeroPassClose2
import CrestPassDark3
import FanFifthFlowEnd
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

open FifthHigh
structure Port (a c k m i j : Nat) (P : Board) : Prop where
  f : Room a c (3*a) P
  par : i=2 ∧ 4≤j ∧ j≤m-2 ∧ j%2=0 ∨ i=3 ∧ j=k+(m-2)
  q : ∀ z,z≤a → (P (3*a+z) ↔ z≠1 ∧ z≠i ∧ z≠j ∧ z≠k+m)
  cap : ∀ z,P z → 4*a<z → 4*a+k+5≤z ∧ z<4*a+k+m ∧
    (i=2 → 4*a+k+j<z) ∧ (i=3 → z≤4*a+k+(m-3))
  ev : ys a k P%2=0

theorem Port.nest (s : Bounds a c k m) (g : Port a c k m 3 j P) :
    Answer a c P (2*a+(k+m)) (3*a-2) := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w
  have p:=g.par
  let R:=Interval.duo a c P (2*a+(k+m)) (3*a-2)
  refine ⟨g.f.haveAt _ (by omega) (by omega),⟨g.f.haveAt _ (by omega) (by omega),
    by unfold D;omega⟩,Nest.loss s (P:=R) ?_⟩
  refine ⟨⟨(g.f.toReady.keep s.toSize (by omega)).keep s.toSize (by omega),
    fun z l u=>⟨⟨g.f.haveAt _ l (by omega),by unfold D;omega⟩,by unfold D;omega⟩⟩,
    ⟨.inl rfl,?_,?_⟩,?_,?_⟩
  · intro z l;unfold R Interval.duo cut D;rw [and_iff_right (g.f.haveAt _ (by omega) (by omega))];omega
  · intro z l;unfold R Interval.duo cut D;rw [g.q _ l];omega
  · intro z q h;have :=g.cap _ q.1.1 h;omega
  rw [popEq (Q:=P) (by
    intro z l u;unfold R;rw [duo_eq];apply and_iff_left_of_imp
    intro q;have :=g.cap _ q (by omega);unfold Gone D;omega)]
  exact g.ev

theorem Port.dark (s : Bounds a c k m) (g : Port a c k m 3 j P) :
    Answer a c P (3*a+(k+(m-1))) (4*a) := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w
  have p:=g.par
  let R:=Interval.duo a c P (3*a+(k+(m-1))) (4*a)
  have q (z) (l:z≤a) : R (3*a+z) ↔ z≠1 ∧ z≠3 ∧ z<k+(m-2) := by
    unfold R Interval.duo cut D;rw [g.q _ l];omega
  refine ⟨(g.q _ (by omega)).mpr (by omega),⟨by rw [show 4*a=3*a+a by omega,g.q _ (by omega)];omega,
    by unfold D;omega⟩,dark3 s (closeBoth s).2 (P:=R) ?_ (by unfold Night;rw [q _ (by omega)];omega)⟩
  refine ⟨kept s.toSize g.f (by omega) (by omega),(q 0 (by omega)).mpr (by omega),
    by rw [q _ (by omega)];omega,by rw [q _ (by omega)];omega,
    fun i l u=>(q _ (by omega)).mpr (by omega),?_,?_,?_⟩
  · intro z t l;have v:=g.cap _ t.1.1 (by have :=t.2;unfold D at this;omega);omega
  · unfold hs
    rw [Rim.popAdd _ (j:=k+(m-2)) (by omega) (by omega),
      twoPop (by omega : 1≤1) (by omega) (by omega : 1≤3) (by omega) (by omega)
        (by intro z l u;unfold CrestPass.hole;rw [q _ (by omega)];omega),
      popfull (by intro z l u;unfold CrestPass.hole;rw [q _ (by omega)];omega)]
    omega
  unfold ys
  rw [popEq (Q:=P) (by
    intro z l u;unfold R;rw [duo_eq];apply and_iff_left_of_imp
    intro q;have :=g.cap _ q (by omega);unfold Gone D;omega)]
  exact g.ev
#print axioms Port.nest
#print axioms Port.dark
end
end Screen.DuoPass.FanFifth
