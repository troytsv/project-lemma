import FanFifthTrio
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

structure Nest (a c k m : Nat) (P : Board) : Prop where
  f : Room a c (3*a-2) P
  t : Trio a k m (5*a) P
  cap : ∀ z,P z → 4*a<z → 4*a+k+5≤z ∧ z≤4*a+k+(m-3)
  ev : pop P (4*a+k+1) (5*a)%2=0

theorem Nest.north (s : Bounds a c k m) (g : Nest a c k m P) (l : 6≤i) (u : i≤m-3) :
    Answer a c P (2*a+k+i) (2*a+(m-1)) := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w
  refine CrestRead.start s.toSize s.e g.f (by omega) (by omega) (by omega) (by omega)
    (by unfold D;omega) (by intro z _;unfold D;omega) ?_
  intro r n w h
  let R:=Interval.duo a c P (2*a+k+i) (2*a+(m-1))
  have d (z) (b:z<a) : R (2*a+z) ↔ z<k+(m-1) ∧ z≠k+i ∧ z≠m-1 := by
    unfold R Interval.duo cut D;rw [g.t.d _ b];omega
  have q (z) (b:z≤a) : R (3*a+z) ↔ z≠1 ∧ z≠3 ∧ z<m-1 := by
    unfold R Interval.duo cut D;rw [g.t.q _ b];omega
  have tp : Profile.tip a R=right := by
    simp only [Profile.tip,right,Tip.mk.injEq,onB,offB]
    rw [show 4*a=3*a+a by omega,q _ (by omega),show 2*a=2*a+0 by rfl,show 3*a=3*a+0 by rfl,d 0 (by omega),q 0 (by omega)];omega
  have sz : ∀ z,m<z → z≤m+(1+2*r) → Profile.slot a R z=lit := by
    intro z p v;rw [slotLit,d _ (by omega),q _ (by omega)];omega
  change CrestRead.inside (joint a k R) (Profile.tip a R) n
    (header n (joint a k R) (CrestRead.outside m (Profile.slot a R) r 3))=1
  have b (z) (p:1≤z) (v:z≤m) : joint a k R z=
      ⟨decide (z≠1 ∧ z≠3 ∧ z<m-1),decide (z≠m-1),false,decide (z<m-1 ∧ z≠i)⟩ := by
    simp only [joint,Joint.mk.injEq,Nat.add_assoc (3*a) k,Nat.add_assoc (2*a) k]
    refine ⟨Bool.eq_iff_iff.mpr ?_,Bool.eq_iff_iff.mpr ?_,?_,Bool.eq_iff_iff.mpr ?_⟩
    all_goals simp only [onB,offB,decide_eq_true_eq,d _ (by omega : z<a),q _ (by omega : z≤a),
      q _ (by omega : k+z≤a),d _ (by omega : k+z<a)] <;> omega
  rw [tp,normal r sz]
  apply Mark.read marks.2 n i
  · rw [header,show 3+2*n+3=m by omega,show 3+2*n+2=m-1 by omega,show 3+2*n+1=m-2 by omega,
      b m (by omega) (by omega),b (m-1) (by omega) (by omega),b (m-2) (by omega) (by omega),
      ite_eq_left (by omega : i≤3+2*n)]
    rw [decide_eq_false (by omega : ¬(m≠1 ∧ m≠3 ∧ m<m-1)),
      decide_eq_true (by omega : (m≠m-1)),
      decide_eq_false (by omega : ¬(m<m-1 ∧ m≠i)),decide_eq_false (by omega : ¬(m-1≠1 ∧ m-1≠3 ∧ m-1<m-1)),
      decide_eq_false (by omega : ¬(m-1≠m-1)),
      decide_eq_false (by omega : ¬(m-1<m-1 ∧ m-1≠i)),decide_eq_true (by omega : (m-2≠1 ∧ m-2≠3 ∧ m-2<m-1)),
      decide_eq_true (by omega : (m-2≠m-1)),
      decide_eq_true (by omega : (m-2<m-1 ∧ m-2≠i))]
    decide +kernel
  · intro z v t
    rw [b _ (by omega) (by omega)]
    split
    · rw [decide_eq_true (by omega : (z≠1 ∧ z≠3 ∧ z<m-1)),
      decide_eq_true (by omega : (z≠m-1)),
      decide_eq_false (by omega : ¬(z<m-1 ∧ z≠i))];exact .head _
    rw [decide_eq_true (by omega : (z≠1 ∧ z≠3 ∧ z<m-1)),
      decide_eq_true (by omega : (z≠m-1)),
      decide_eq_true (by omega : (z<m-1 ∧ z≠i))];rfl
  rw [ite_eq_right (by omega : ¬i≤3),b 3 (by omega) (by omega),b 2 (by omega) (by omega),
    b 1 (by omega) (by omega)]
  rw [decide_eq_false (by omega : ¬(3≠1 ∧ 3≠3 ∧ 3<m-1)),
      decide_eq_true (by omega : (3≠m-1)),
      decide_eq_true (by omega : (3<m-1 ∧ 3≠i)),decide_eq_true (by omega : (2≠1 ∧ 2≠3 ∧ 2<m-1)),
      decide_eq_true (by omega : (2≠m-1)),
      decide_eq_true (by omega : (2<m-1 ∧ 2≠i)),decide_eq_false (by omega : ¬(1≠1 ∧ 1≠3 ∧ 1<m-1)),
      decide_eq_true (by omega : (1≠m-1)),
      decide_eq_true (by omega : (1<m-1 ∧ 1≠i))]
  exact .head _
#print axioms Nest.north

end
end Screen.DuoPass.FanFifth
