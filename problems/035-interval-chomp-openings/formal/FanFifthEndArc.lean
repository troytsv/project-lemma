import FanFifthEndDrift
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

def ridge (k m i j v z : Nat) : Joint :=
  ⟨decide (z≠1 ∧ z≠i ∧ z≠j ∧ (v=0 ∨ z≠3 ∧ z≠v)),true,
    decide (k+z≠j ∧ z≠m),decide (z≠m)⟩


theorem climb {f : Nat → Joint} (n i z : Nat) (l:3≤i) (e:i%2=1) (u:i≤3+2*n)
    (stay : stride solid solid z=z)
    (b : ∀ t,i<t→t≤3+2*n→f t=solid)
    (done : ∀ d,3+2*d=i→ CrestRead.inside f right d z=1) :
    CrestRead.inside f right n z=1 := by
  induction n with
  | zero =>exact done _ (by omega)
  | succ n ih =>
    by_cases x:i=3+2*(n+1)
    · exact done _ x.symm
    rw [CrestRead.inside,b _ (by omega) (by omega),b (3+2*n+1) (by omega) (by omega),stay]
    exact ih (by omega) (fun t l u=>b _ l (by omega))

theorem Arc.base (s : Bounds a c k m) (p : Arc a c k m i j v P)
    {f : Nat → Joint} (n : Nat) (hn:3+2*n=i) (_hi:i≤m-3)
    (h : ∀ z,1≤z→z≤i→f z=ridge k m i j v z) :
    CrestRead.inside f right n (if j≤k then 147 else 148)=1 := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w
  have l:=p.l;have u:=p.u;have e:=p.odd;have b:=p.key;have v':=p.mark
  have t : j≥m-1 := by omega
  cases n with
  | zero =>
    have r : i=3 := by omega
    rw [CrestRead.inside,h 3 (by omega) (by omega),h 2 (by omega) (by omega),h 1 (by omega) (by omega)]
    unfold ridge
    rcases (by omega : j≤k ∨ j=k+1 ∨ j=k+2 ∨ j=k+3) with h|h|h|h
    · rw [ite_eq_left (by omega : j≤k),
      decide_eq_false (by omega : ¬(3≠1 ∧ 3≠i ∧ 3≠j ∧ (v=0 ∨ 3≠3 ∧ 3≠v))),
      decide_eq_true (by omega : (k+3≠j ∧ 3≠m)),
      decide_eq_true (by omega : (3≠m)),decide_eq_true (by omega : (2≠1 ∧ 2≠i ∧ 2≠j ∧ (v=0 ∨ 2≠3 ∧ 2≠v))),
      decide_eq_true (by omega : (k+2≠j ∧ 2≠m)),
      decide_eq_true (by omega : (2≠m)),decide_eq_false (by omega : ¬(1≠1 ∧ 1≠i ∧ 1≠j ∧ (v=0 ∨ 1≠3 ∧ 1≠v))),
      decide_eq_true (by omega : (k+1≠j ∧ 1≠m)),
      decide_eq_true (by omega : (1≠m))]
      decide +kernel
    · rw [ite_eq_right (by omega : ¬j≤k),
      decide_eq_false (by omega : ¬(3≠1 ∧ 3≠i ∧ 3≠j ∧ (v=0 ∨ 3≠3 ∧ 3≠v))),
      decide_eq_true (by omega : (k+3≠j ∧ 3≠m)),
      decide_eq_true (by omega : (3≠m)),decide_eq_true (by omega : (2≠1 ∧ 2≠i ∧ 2≠j ∧ (v=0 ∨ 2≠3 ∧ 2≠v))),
      decide_eq_true (by omega : (k+2≠j ∧ 2≠m)),
      decide_eq_true (by omega : (2≠m)),decide_eq_false (by omega : ¬(1≠1 ∧ 1≠i ∧ 1≠j ∧ (v=0 ∨ 1≠3 ∧ 1≠v))),
      decide_eq_false (by omega : ¬(k+1≠j ∧ 1≠m)),
      decide_eq_true (by omega : (1≠m))]
      decide +kernel
    · rw [ite_eq_right (by omega : ¬j≤k),
      decide_eq_false (by omega : ¬(3≠1 ∧ 3≠i ∧ 3≠j ∧ (v=0 ∨ 3≠3 ∧ 3≠v))),
      decide_eq_true (by omega : (k+3≠j ∧ 3≠m)),
      decide_eq_true (by omega : (3≠m)),decide_eq_true (by omega : (2≠1 ∧ 2≠i ∧ 2≠j ∧ (v=0 ∨ 2≠3 ∧ 2≠v))),
      decide_eq_false (by omega : ¬(k+2≠j ∧ 2≠m)),
      decide_eq_true (by omega : (2≠m)),decide_eq_false (by omega : ¬(1≠1 ∧ 1≠i ∧ 1≠j ∧ (v=0 ∨ 1≠3 ∧ 1≠v))),
      decide_eq_true (by omega : (k+1≠j ∧ 1≠m)),
      decide_eq_true (by omega : (1≠m))]
      decide +kernel
    · rw [ite_eq_right (by omega : ¬j≤k),
      decide_eq_false (by omega : ¬(3≠1 ∧ 3≠i ∧ 3≠j ∧ (v=0 ∨ 3≠3 ∧ 3≠v))),
      decide_eq_false (by omega : ¬(k+3≠j ∧ 3≠m)),
      decide_eq_true (by omega : (3≠m)),decide_eq_true (by omega : (2≠1 ∧ 2≠i ∧ 2≠j ∧ (v=0 ∨ 2≠3 ∧ 2≠v))),
      decide_eq_true (by omega : (k+2≠j ∧ 2≠m)),
      decide_eq_true (by omega : (2≠m)),decide_eq_false (by omega : ¬(1≠1 ∧ 1≠i ∧ 1≠j ∧ (v=0 ∨ 1≠3 ∧ 1≠v))),
      decide_eq_true (by omega : (k+1≠j ∧ 1≠m)),
      decide_eq_true (by omega : (1≠m))]
      decide +kernel
  | succ n =>
    rw [CrestRead.inside,show 3+2*n+2=i by omega,show 3+2*n+1=i-1 by omega,
      h i (by omega) (by omega),h (i-1) (by omega) (by omega)]
    apply drift n _ v (by omega)
    · have e : j≤k ∨ j=k+i ∨ j=k+(i-1) := by omega
      unfold ridge
      rw [decide_eq_false (by omega : ¬(i≠1 ∧ i≠i ∧ i≠j ∧ (v=0 ∨ i≠3 ∧ i≠v))),
          decide_eq_true (by omega : i≠m),decide_eq_true (by omega : i-1≠m)]
      by_cases d:i-1=v
      · rw [ite_eq_right (by omega : v≠0)]
        unfold fleet
        rw [ite_eq_left (by omega : 3+2*n<v),
          decide_eq_false (by omega : ¬(i-1≠1 ∧ i-1≠i ∧ i-1≠j ∧ (v=0 ∨ i-1≠3 ∧ i-1≠v)))]
        rcases e with g|g|g
        all_goals first
          | rw [ite_eq_left (by omega : j≤k),decide_eq_true (by omega : k+i≠j ∧ i≠m),
              decide_eq_true (by omega : k+(i-1)≠j ∧ i-1≠m)]
          | rw [ite_eq_right (by omega : ¬j≤k),decide_eq_false (by omega : ¬(k+i≠j ∧ i≠m)),
              decide_eq_true (by omega : k+(i-1)≠j ∧ i-1≠m)]
          | rw [ite_eq_right (by omega : ¬j≤k),decide_eq_true (by omega : k+i≠j ∧ i≠m),
              decide_eq_false (by omega : ¬(k+(i-1)≠j ∧ i-1≠m))]
        all_goals decide +kernel
      rw [decide_eq_true (by omega : i-1≠1 ∧ i-1≠i ∧ i-1≠j ∧ (v=0 ∨ i-1≠3 ∧ i-1≠v))]
      unfold fleet;rw [ite_eq_right (by omega : ¬3+2*n<v),ite_self]
      rcases e with g|g|g
      all_goals first
        | rw [ite_eq_left (by omega : j≤k),decide_eq_true (by omega : k+i≠j ∧ i≠m),
            decide_eq_true (by omega : k+(i-1)≠j ∧ i-1≠m)]
        | rw [ite_eq_right (by omega : ¬j≤k),decide_eq_false (by omega : ¬(k+i≠j ∧ i≠m)),
            decide_eq_true (by omega : k+(i-1)≠j ∧ i-1≠m)]
        | rw [ite_eq_right (by omega : ¬j≤k),decide_eq_true (by omega : k+i≠j ∧ i≠m),
            decide_eq_false (by omega : ¬(k+(i-1)≠j ∧ i-1≠m))]
      all_goals decide +kernel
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

end
end Screen.DuoPass.FanFifth
