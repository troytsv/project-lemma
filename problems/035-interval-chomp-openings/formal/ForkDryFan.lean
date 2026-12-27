import ZeroPassShearGap
import ForkDryFanDone
namespace Screen.DuoPass.FanFifth
open Interval Current.Wide.Arch Screen.Coast FifthHigh
variable {a c k m i:Nat} {P:Board}

theorem splitAll (s:Bounds a c k m)
    (f:Room a c (3*a) P) (l:3≤i) (u:i≤m-3)
    (q:∀ z,z≤a→(P (3*a+z) ↔ z≠i ∧ z≠k+m))
    (stop:∀ z,P (4*a+z) → z<i ∨ k+i<z ∧ z<k+m)
    (left:pop P (4*a+1) (4*a+i)%2=0)
    (right:pop P (4*a+k+i+1) (4*a+k+m)%2=0) : Loss a c off P :=
  splitAll0 s (Slant.last s) f l u q stop left right

#print axioms splitAll
end Screen.DuoPass.FanFifth
