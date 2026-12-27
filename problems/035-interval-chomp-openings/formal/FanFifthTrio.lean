import FanFifthMark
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

def Safe (a k m x : Nat) : Prop :=
  x=5*a ∨ x=2*a+k+(m-2) ∨
  3*a+2≤x ∧ x<3*a+(m-3) ∧ x≠3*a+3 ∨
  3*a+k+6≤x ∧ x≤3*a+k+(m-3)

structure Trio (a k m x : Nat) (P : Board) : Prop where
  safe : Safe a k m x
  d : ∀ z,z<a → (P (2*a+z) ↔ z<k+(m-1) ∧ 2*a+z≠x)
  q : ∀ z,z≤a → (P (3*a+z) ↔ z≠1 ∧ z≠3 ∧ z<k+(m-2) ∧ 3*a+z≠x ∧ (z≠m+1 ∨ x=5*a))

theorem Trio.body (s : Bounds a c k m) (t : Trio a k m x P) (l : 1≤i) (u : i≤m-3) :
    joint a k P i=⟨decide (i≠1 ∧ i≠3 ∧ 3*a+i≠x),true,decide (3*a+k+i≠x),true⟩ := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w
  have b:=t.safe;unfold Safe at b
  simp only [joint,Joint.mk.injEq]
  constructor; · apply Bool.eq_iff_iff.mpr;rw [onB,t.q _ (by omega),decide_eq_true_eq];omega
  refine ⟨onB.mpr ((t.d _ (by omega)).mpr (by omega)),?_,?_⟩
  · apply Bool.eq_iff_iff.mpr
    rw [Nat.add_assoc,onB,t.q _ (by omega),decide_eq_true_eq];omega
  rw [Nat.add_assoc,onB,t.d _ (by omega)];omega

theorem Trio.run (s : Bounds a c k m) (t : Trio a k m x P)
    (n z : Nat) (h : 3+2*n+3=m)
    (b : (x=5*a ∧ z=140) ∨ (x=2*a+k+(m-2) ∧ z=123) ∨
      (x≠5*a ∧ x≠2*a+k+(m-2) ∧ z=124)) :
    CrestRead.inside (joint a k P) right n z=1 := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w
  have q:=t.safe;unfold Safe at q
  have bod (i) (l:4≤i) (u:i≤m-3) (p:3*a+i≠x) (d:3*a+k+i≠x) :
      joint a k P i=solid := by
    rw [t.body s (by omega) u,decide_eq_true (by omega : i≠1 ∧ i≠3 ∧ 3*a+i≠x),decide_eq_true d];rfl
  have foot : (joint a k P 3,joint a k P 2,joint a k P 1) ∈
      if 3*a+2=x then markV.finish else markV.bottom := by
    rw [t.body s (by omega) (by omega),t.body s (i:=2) (by omega) (by omega),
      t.body s (i:=1) (by omega) (by omega),decide_eq_true (by omega : 3*a+k+3≠x),
      decide_eq_true (by omega : 3*a+k+2≠x),decide_eq_true (by omega : 3*a+k+1≠x)]
    split
    · rw [decide_eq_false (by omega : ¬(2≠1 ∧ 2≠3 ∧ 3*a+2≠x))]
      exact .head _
    rw [decide_eq_true (by omega : 2≠1 ∧ 2≠3 ∧ 3*a+2≠x)]
    exact .head _
  rcases b with ⟨r,rfl⟩|⟨r,rfl⟩|⟨r,d,rfl⟩
  · rw [ite_eq_right (by omega : 3*a+2≠x)] at foot
    apply Mark.read marks.1 n m 140
    · rw [ite_eq_right (by omega : ¬m≤3+2*n)];decide
    · intro j l u;rw [ite_eq_right (by omega : j≠m)];exact bod _ l (by omega) (by omega) (by omega)
    rw [ite_eq_right (by omega : ¬m≤3)];exact foot
  · rw [ite_eq_right (by omega : 3*a+2≠x)] at foot
    cases n with
    | zero => omega
    | succ n =>
      rw [CrestRead.inside,bod _ (by omega) (by omega) (by omega) (by omega),
        bod (3+2*n+1) (by omega) (by omega) (by omega) (by omega),
        show stride solid solid 123=147 by decide +kernel]
      apply Mark.read marks.1 n m 147
      · rw [ite_eq_right (by omega : ¬m≤3+2*n)];decide
      · intro j l u;rw [ite_eq_right (by omega : j≠m)];exact bod _ l (by omega) (by omega) (by omega)
      rw [ite_eq_right (by omega : ¬m≤3)];exact foot
  let j:=if x≤3*a+m then x-3*a else x-(3*a+k)
  have jj : j+3*a=x ∧ x≤3*a+m ∨ j+3*a+k=x ∧ x>3*a+m := by unfold j;split <;>omega
  apply Mark.read marks.1 n j 124
  · rw [ite_eq_left (by unfold j;split <;>omega : j≤3+2*n)];decide
  · intro i l u
    split
    · rw [t.body s (by omega) (by omega)]
      by_cases p:3*a+i=x
      · rw [decide_eq_false (by omega : ¬(i≠1 ∧ i≠3 ∧ 3*a+i≠x)),decide_eq_true (by omega : 3*a+k+i≠x)]
        exact .head _
      have e : 3*a+k+i=x := by omega
      rw [decide_eq_true (by omega : i≠1 ∧ i≠3 ∧ 3*a+i≠x),decide_eq_false (show ¬3*a+k+i≠x from fun ne=>ne e)]
      exact .tail _ (.head _)
    exact bod _ l (by omega) (by omega) (by omega)
  simpa only [show j≤3 ↔ 3*a+2=x by omega] using foot


theorem Trio.loss (s : Bounds a c k m) (t : Trio a k m x P)
    (f : Ready a c P) (cap : ∀ z,P z→z≤4*a) : Loss a c off P := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w;have :=s.e;have :=s.odd
  have q:=t.safe;unfold Safe at q
  obtain ⟨r,l⟩:∃ r, m+(1+2*r)=k := ⟨(k-m)/2,by omega⟩
  obtain ⟨n,u⟩:∃ n, 3+2*n+3=m := ⟨(m-6)/2,by omega⟩
  refine (lowerBoard s.toSize (CrestWord.certify l u) f cap).mp (calculate.mpr ?_)
  have tipEq : Profile.tip a P=right := by
    simp only [Profile.tip,right,Tip.mk.injEq,onB,offB]
    rw [show 2*a=2*a+0 by rfl,show 3*a=3*a+0 by rfl,show 4*a=3*a+a by omega,
      t.d 0 (by omega),t.q 0 (by omega),t.q a (by omega)];omega
  rw [tipEq]
  have o : (CrestRead.outside m (Profile.slot a P) r 3,pop (CrestPass.hole a P) (m+1) (k+1))∈rim := by
    rw [←l,←Nat.zero_add (pop _ _ _)]
    refine runOut r (.head _) (by omega) ?_ ?_
    · intro j b c
      unfold Profile.slot
      rw [onB.mpr ((t.d j (by omega)).mpr (by omega))]
      cases ink P (3*a+j) <;> decide
    rw [Nat.zero_add]
    by_cases e:x=5*a
    · rw [pop0 (by intro z p w h;exact h ((t.q _ (by omega)).mpr (by omega)))];omega
    rw [popSingle (x:=m+1) (P:=CrestPass.hole a P) (by omega) (by omega) (by unfold CrestPass.hole;rw [t.q _ (by omega)];omega)
      (by intro z p w h;unfold CrestPass.hole at h;rw [t.q _ (by omega)] at h;omega)];omega
  have h (j) (b:m-1≤j) (d:j≤m) : joint a k P j=closedJ := by
    simp only [joint,closedJ,Joint.mk.injEq,onB,offB,Nat.add_assoc (3*a) k,Nat.add_assoc (2*a) k]
    rw [t.q _ (by omega),t.d _ (by omega),t.q _ (by omega),t.d _ (by omega)];omega
  have w : joint a k P (m-2)=if x=2*a+k+(m-2) then closedJ else first := by
    split <;> simp only [joint,closedJ,first,Joint.mk.injEq,onB,offB,Nat.add_assoc (3*a) k,Nat.add_assoc (2*a) k]
    all_goals rw [t.q _ (by omega),t.d _ (by omega),t.q _ (by omega),t.d _ (by omega)];omega
  apply t.run s n _ u
  rw [header,h _ (by omega) (by omega),h _ (by omega) (by omega),show 3+2*n+1=m-2 by omega,w]
  by_cases e:x=5*a
  · rw [pop0 (by intro z p w h;exact h ((t.q _ (by omega)).mpr (by omega)))] at o
    simp [rim] at o
    left;refine ⟨e,?_⟩;rw [o,ite_eq_right (by omega : x≠2*a+k+(m-2))];decide +kernel
  rw [popSingle (x:=m+1) (P:=CrestPass.hole a P) (by omega) (by omega) (by unfold CrestPass.hole;rw [t.q _ (by omega)];omega)
      (by intro z p w h;unfold CrestPass.hole at h;rw [t.q _ (by omega)] at h;omega)] at o
  simp [rim] at o
  right
  split
  · left;refine ⟨by assumption,?_⟩;rcases o with d|d <;> rw [d] <;> decide +kernel
  right;refine ⟨e,by assumption,?_⟩;rcases o with d|d <;> rw [d] <;> decide +kernel
#print axioms Trio.loss
end
end Screen.DuoPass.FanFifth
