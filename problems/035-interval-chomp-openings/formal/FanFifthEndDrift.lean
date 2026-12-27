import FanFifthShoreReply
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
structure Arc (a c k m i j v : Nat) (P : Board) : Prop where
  f : Room a c (3*a) P
  l : 3≤i
  u : i<m
  odd : i%2=1
  key : (i=3 ∧ m-1≤j ∧ j≤k+3) ∨ (i≤m-3 ∧ m<j ∧ j≤k) ∨
    (i≤m-3 ∧ k+(i-1)≤j ∧ j≤k+i) ∨ i=m-1 ∧ j=k+i
  mark : v=0 ∨ (4≤v ∧ v<i ∧ v%2=0)
  q : ∀ z, z≤a → (P (3*a+z) ↔ z≠i ∧ z≠j ∧ z≠k+m ∧ (v=0 ∨ z≠3 ∧ z≠v))
  tip : P (4*a+1)
  cap : ∀ z,P z→4*a+1<z→4*a+3≤z ∧ z<4*a+i ∧ v=0
  twin : ∀ z, 3≤z → z<i → z%2=1 → (P (4*a+z) ↔ P (4*a+(z+1)))

def fleet (v r z : Nat) : Prop := if r<v then z∈([513,146,204]:List Nat) else z∈([460,131]:List Nat)
theorem drift {f : Nat → Joint} (n z v : Nat) (ev:v=0 ∨ 4≤v ∧ v%2=0)
    (s : if v=0 then z∈([460,131]:List Nat) else fleet v (3+2*n) z)
    (p : ∀ i,4≤i→i≤3+2*n→ f i=if i=v then behindH else solid)
    (u : f 3=if v=0 then solid else behindH) (b : f 2=solid) (o : f 1=behindH) :
    CrestRead.inside f right n z=1 := by
  induction n generalizing z with
  | zero =>
    rw [CrestRead.inside,u,b,o]
    by_cases g:v=0
    · rw [ite_eq_left g] at s ⊢
      simp at s;rcases s with rfl|rfl <;> decide +kernel
    rw [ite_eq_right g] at s ⊢
    unfold fleet at s;rw [ite_eq_left (by omega : 3+2*0<v)] at s
    simp at s;rcases s with rfl|rfl|rfl <;> decide +kernel
  | succ n ih =>
    rw [CrestRead.inside,p _ (by omega) (by omega),p _ (by omega) (by omega),
      ite_eq_right (by omega : 3+2*n+2≠v)]
    refine ih _ ?_ (fun i b u=>p _ b (by omega))
    by_cases g:v=0
    · rw [ite_eq_left g] at s ⊢
      rw [ite_eq_right (by omega : 3+2*n+1≠v)]
      simp at s;rcases s with rfl|rfl <;> decide +kernel
    rw [ite_eq_right g] at s ⊢
    unfold fleet at s ⊢
    split at s
    · rw [ite_eq_left (by omega : 3+2*n<v),ite_eq_right (by omega : 3+2*n+1≠v)]
      simp at s;rcases s with rfl|rfl|rfl <;> decide +kernel
    split
    · rw [ite_eq_left (by omega : 3+2*n+1=v)]
      simp at s;rcases s with rfl|rfl <;> decide +kernel
    rw [ite_eq_right (by omega : 3+2*n+1≠v)]
    simp at s;rcases s with rfl|rfl <;> decide +kernel

#print axioms drift
end
end Screen.DuoPass.FanFifth
