import GapPassFrontJoin
import ZeroPassMatched
namespace Screen.Coast.GapPass
open Interval Current.Wide.Arch Current.Wide.Arch.Profile Current.Wide.Arch.CrestRead
noncomputable section
variable {a c k n m r i j t x y z : Nat} {P R : Board}
set_option maxHeartbeats 3400000
set_option maxRecDepth 5000

open CrestPass

open Narrow
namespace Solo


theorem oddHead (s : Bounds a c k n) (f : Room a c (3*a) P)
    (l : 3≤i) (g : i<j) (u : j≤n) (o : i%2=1)
    (q : ∀ r, r≤a → (P (3*a+r) ↔ r≠j))
    (cap : ∀ z, P z → z≤4*a ∨ (4*a+i≤z ∧ z<4*a+j) ∨ (4*a+k+j<z ∧ z≤5*a))
    (low : P (4*a+i)) (tip : P (5*a))
    (left : pop P (4*a+2) (4*a+n+1)%2=1)
    (right : pop P (4*a+k+1) (5*a+1)%2=1) : Loss a c off P :=
  fromTip (Screen.DuoPass.FifthHigh.matchedTip s) s f l g u o q cap low tip left right

#print axioms oddHead
end Solo
end
end Screen.Coast.GapPass
