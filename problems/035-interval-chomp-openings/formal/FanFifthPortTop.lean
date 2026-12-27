import FanFifthPortReply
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

theorem Port.top (s : Bounds a c k m) (g : Port a c k m i j P) :
    Answer a c P (4*a) (3*a+(m+1)) := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w
  have p:=g.par
  let R:=Interval.duo a c P (4*a) (3*a+(m+1))
  have q (z) (l:z≤a) : R (3*a+z) ↔ z≠1 ∧ z≠i ∧ z≠j ∧ z≠m+1 ∧ z<k+m := by
    unfold R Interval.duo cut D;rw [g.q _ l];omega
  refine ⟨by rw [show 4*a=3*a+a by omega,g.q _ (by omega)];omega,
    ⟨(g.q (m+1) (by omega)).mpr (by omega),by unfold D;omega⟩,
    Narrow.bareAny s (P:=R) (kept s.toSize g.f (by omega) (by omega)) ((q 0 (by omega)).mpr (by omega))
      ?_ (.inr ?_) ?_ ⟨m+2,by omega,by omega,(q _ (by omega)).mpr (by omega)⟩⟩
  · intro z r;apply Nat.le_of_not_gt;intro h
    have :=g.cap _ r.1.1 h;exact r.2 (by unfold D;omega)
  · rw [show 4*a=3*a+a by omega,Nat.add_assoc (3*a) k m,q _ (by omega),q _ (by omega)];omega
  rw [Rim.popAdd _ (j:=k+m) (by omega) (by omega),Rim.popAdd _ (j:=2) (by omega) (by omega),
    threePop (by omega : 2≤i) (by omega : i<k+m) (by omega : 2≤j) (by omega) (by omega)
      (by omega : 2≤m+1) (by omega) (by omega) (by omega)
      (by intro z l u;unfold CrestPass.hole;rw [q _ (by omega)];omega),
    popfull (by intro z l u;unfold CrestPass.hole;rw [q _ (by omega)];omega),
    popfull (by intro z l u;unfold CrestPass.hole;rw [q _ (by omega)];omega)]
  omega
#print axioms Port.top
end
end Screen.DuoPass.FanFifth
