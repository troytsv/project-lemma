import DuoPassYOdd
import GapPassEven
namespace Screen.DuoPass.Y
open Interval Current.Wide.Arch Current.Wide.Arch.CrestPass
open Current.Wide.Arch.Profile Current.Wide.Arch.CrestRead
noncomputable section
variable {a c k m i j x y t s b : Nat} {P Q : Board}
set_option maxRecDepth 5000
set_option maxHeartbeats 1200000

open Screen.Coast Cycle
variable {r z u v : Nat} {W : Board}

theorem odd (s : Bounds a c k m) (f : Room a c (3*a) P)
    (q0 : P (3*a)) (q1 : P (3*a+1)) (q2 : ¬P (3*a+2))
    (t : ∀ z, P z → z≤4*a+1 ∨ (4*a+k+3≤z ∧ z<5*a))
    (x : P (4*a+1)) (p : Pairs a k m P) (o : pop P (4*a+k+3) (5*a)%2=1) :
    Loss a c off P :=
  runOdd s (even s (Cycle.noY s)) ⟨f,q0,q1,q2,t,x,.inl p,p.parity s,o⟩

theorem single (s : Bounds a c k m) (f : Room a c (3*a) P)
    (t : ∀ z, P z → z≤4*a ∨ (4*a+k+3≤z ∧ z<5*a))
    (o : pop P (4*a+k+3) (5*a)%2=0)
    (l : 3≤j) (u : j≤a) (q : ∀ b, b≤a → (P (3*a+b) ↔ b≠2 ∧ b≠j)) :
    Loss a c off P :=
  singleWith (even s (Cycle.noY s)) f t o l u q
#print axioms odd
#print axioms single

end
end Screen.DuoPass.Y

