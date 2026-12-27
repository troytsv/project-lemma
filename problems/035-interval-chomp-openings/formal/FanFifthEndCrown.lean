import FanFifthEndArc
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

theorem Arc.run (s : Bounds a c k m) (p : Arc a c k m i j v P)
    {f : Nat → Joint} (n z : Nat) (hn:3+2*n+3=m)
    (h : ∀ z,1≤z→z≤m→f z=ridge k m i j v z)
    (d : (z,if m<j ∧ j≤k then 1 else 0)∈rim) :
    CrestRead.inside f right n (header n f z)=1 := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w;have :=s.e
  have l:=p.l;have u:=p.u;have e:=p.odd;have b:=p.key;have v':=p.mark
  rw [header,hn,show 3+2*n+2=m-1 by omega,show 3+2*n+1=m-2 by omega,
    h m (by omega) (by omega),h (m-1) (by omega) (by omega),h (m-2) (by omega) (by omega)]
  have t : j≥m-1 := by omega
  by_cases w:i=m-1
  · rw [ite_eq_right (by omega : ¬(m<j ∧ j≤k))] at d
    simp [rim] at d;subst z
    apply drift n _ v (by omega)
    · unfold ridge
      rw [decide_eq_true (by omega : (m≠1 ∧ m≠i ∧ m≠j ∧ (v=0 ∨ m≠3 ∧ m≠v))),
      decide_eq_false (by omega : ¬(k+m≠j ∧ m≠m)),
      decide_eq_false (by omega : ¬(m≠m)),decide_eq_false (by omega : ¬((m-1)≠1 ∧ (m-1)≠i ∧ (m-1)≠j ∧ (v=0 ∨ (m-1)≠3 ∧ (m-1)≠v))),
      decide_eq_false (by omega : ¬(k+(m-1)≠j ∧ (m-1)≠m)),
      decide_eq_true (by omega : ((m-1)≠m))]
      by_cases a':m-2=v
      · rw [ite_eq_right (by omega : v≠0)]
        unfold fleet
        rw [ite_eq_left (by omega : 3+2*n<v),decide_eq_false (by omega : ¬((m-2)≠1 ∧ (m-2)≠i ∧ (m-2)≠j ∧ (v=0 ∨ (m-2)≠3 ∧ (m-2)≠v))),
      decide_eq_true (by omega : (k+(m-2)≠j ∧ (m-2)≠m)),
      decide_eq_true (by omega : ((m-2)≠m))]
        decide +kernel
      unfold fleet;rw [ite_eq_right (by omega : ¬3+2*n<v),ite_self,decide_eq_true (by omega : ((m-2)≠1 ∧ (m-2)≠i ∧ (m-2)≠j ∧ (v=0 ∨ (m-2)≠3 ∧ (m-2)≠v))),
      decide_eq_true (by omega : (k+(m-2)≠j ∧ (m-2)≠m)),
      decide_eq_true (by omega : ((m-2)≠m))]
      decide +kernel
    · intro z b d;rw [h _ (by omega) (by omega)]
      unfold ridge;rw [decide_eq_true (by omega : k+z≠j ∧ z≠m),decide_eq_true (by omega : z≠m)]
      split
      · rw [decide_eq_false (by omega : ¬(z≠1 ∧ z≠i ∧ z≠j ∧ (v=0 ∨ z≠3 ∧ z≠v)))];rfl
      rw [decide_eq_true (by omega : z≠1 ∧ z≠i ∧ z≠j ∧ (v=0 ∨ z≠3 ∧ z≠v))];rfl
    · rw [h _ (by omega) (by omega)]
      unfold ridge;rw [decide_eq_true (by omega : k+3≠j ∧ 3≠m),decide_eq_true (by omega : 3≠m)]
      split
      · rw [decide_eq_true (by omega : 3≠1 ∧ 3≠i ∧ 3≠j ∧ (v=0 ∨ 3≠3 ∧ 3≠v))];rfl
      rw [decide_eq_false (by omega : ¬(3≠1 ∧ 3≠i ∧ 3≠j ∧ (v=0 ∨ 3≠3 ∧ 3≠v)))];rfl
    · rw [h _ (by omega) (by omega)]
      unfold ridge
      rw [decide_eq_true (by omega : 2≠1 ∧ 2≠i ∧ 2≠j ∧ (v=0 ∨ 2≠3 ∧ 2≠v)),
        decide_eq_true (by omega : k+2≠j ∧ 2≠m),decide_eq_true (by omega : 2≠m)];rfl
    rw [h _ (by omega) (by omega)]
    unfold ridge
    rw [decide_eq_false (by omega : ¬(1≠1 ∧ 1≠i ∧ 1≠j ∧ (v=0 ∨ 1≠3 ∧ 1≠v))),
      decide_eq_true (by omega : k+1≠j ∧ 1≠m),decide_eq_true (by omega : 1≠m)];rfl

  have r : openAt (ridge k m i j v m) (ridge k m i j v (m-1)) (ridge k m i j v (m-2)) z =
      if j≤k then 147 else 148 := by
    unfold ridge
    rw [decide_eq_true (by omega : ((m-2)≠1 ∧ (m-2)≠i ∧ (m-2)≠j ∧ (v=0 ∨ (m-2)≠3 ∧ (m-2)≠v))),
      decide_eq_true (by omega : (k+(m-2)≠j ∧ (m-2)≠m)),
      decide_eq_true (by omega : ((m-2)≠m))]
    by_cases q:m<j ∧ j≤k
    · rw [ite_eq_left q] at d;simp [rim] at d
      rw [ite_eq_left q.2,decide_eq_true (by omega : (m≠1 ∧ m≠i ∧ m≠j ∧ (v=0 ∨ m≠3 ∧ m≠v))),
      decide_eq_false (by omega : ¬(k+m≠j ∧ m≠m)),
      decide_eq_false (by omega : ¬(m≠m)),decide_eq_true (by omega : ((m-1)≠1 ∧ (m-1)≠i ∧ (m-1)≠j ∧ (v=0 ∨ (m-1)≠3 ∧ (m-1)≠v))),
      decide_eq_true (by omega : (k+(m-1)≠j ∧ (m-1)≠m)),
      decide_eq_true (by omega : ((m-1)≠m))]
      rcases d with rfl|rfl <;> decide +kernel
    rw [ite_eq_right q] at d;simp [rim] at d;subst z
    rcases (by omega:j=m-1 ∨ j=m ∨ k<j) with g|g|g
    · rw [ite_eq_left (by omega : j≤k),decide_eq_true (by omega : (m≠1 ∧ m≠i ∧ m≠j ∧ (v=0 ∨ m≠3 ∧ m≠v))),
      decide_eq_false (by omega : ¬(k+m≠j ∧ m≠m)),
      decide_eq_false (by omega : ¬(m≠m)),decide_eq_false (by omega : ¬((m-1)≠1 ∧ (m-1)≠i ∧ (m-1)≠j ∧ (v=0 ∨ (m-1)≠3 ∧ (m-1)≠v))),
      decide_eq_true (by omega : (k+(m-1)≠j ∧ (m-1)≠m)),
      decide_eq_true (by omega : ((m-1)≠m))]
      decide +kernel
    · rw [ite_eq_left (by omega : j≤k),decide_eq_false (by omega : ¬(m≠1 ∧ m≠i ∧ m≠j ∧ (v=0 ∨ m≠3 ∧ m≠v))),
      decide_eq_false (by omega : ¬(k+m≠j ∧ m≠m)),
      decide_eq_false (by omega : ¬(m≠m)),decide_eq_true (by omega : ((m-1)≠1 ∧ (m-1)≠i ∧ (m-1)≠j ∧ (v=0 ∨ (m-1)≠3 ∧ (m-1)≠v))),
      decide_eq_true (by omega : (k+(m-1)≠j ∧ (m-1)≠m)),
      decide_eq_true (by omega : ((m-1)≠m))]
      decide +kernel
    · rw [ite_eq_right (by omega : ¬j≤k),decide_eq_true (by omega : (m≠1 ∧ m≠i ∧ m≠j ∧ (v=0 ∨ m≠3 ∧ m≠v))),
      decide_eq_false (by omega : ¬(k+m≠j ∧ m≠m)),
      decide_eq_false (by omega : ¬(m≠m)),decide_eq_true (by omega : ((m-1)≠1 ∧ (m-1)≠i ∧ (m-1)≠j ∧ (v=0 ∨ (m-1)≠3 ∧ (m-1)≠v))),
      decide_eq_true (by omega : (k+(m-1)≠j ∧ (m-1)≠m)),
      decide_eq_true (by omega : ((m-1)≠m))]
      decide +kernel
  rw [r]
  apply climb n i _ l e (by omega)
  · split <;> decide +kernel
  · intro r l u
    rw [h _ (by omega) (by omega)]
    unfold ridge
    rw [decide_eq_true (by omega : (r≠1 ∧ r≠i ∧ r≠j ∧ (v=0 ∨ r≠3 ∧ r≠v))),
      decide_eq_true (by omega : (k+r≠j ∧ r≠m)),
      decide_eq_true (by omega : (r≠m))];rfl
  exact fun d' r'=>p.base s _ r' (by omega) (fun z l u=>h _ l (by omega))
#print axioms Arc.run
end
end Screen.DuoPass.FanFifth
