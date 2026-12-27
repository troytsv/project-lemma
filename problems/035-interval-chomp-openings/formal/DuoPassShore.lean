import DuoPassChannelJoin
import CrestPassSingle
namespace Screen.Coast.Narrow
open Interval Layers Current.Wide.Arch
open Current.Wide.Arch.Profile Current.Wide.Arch.CrestRead Current.Wide.Arch.CrestPass Screen.DuoPass.FifthHigh
noncomputable section
variable {a c k n i j r x y z t b s : Nat} {P Q W : Board}
set_option maxHeartbeats 3000000
set_option maxRecDepth 5000
namespace Shore
variable {l u d m : Nat}

theorem shells (s : Bounds a c k n) : Shell.Guard a c k n :=
  fun f q0 q1 fill d lo hi present cap good=>singleY s f q0 q1 fill d lo hi present cap good

theorem Lower.whole (s : Bounds a c k n) (h : Lower a c P)
    (x) (l : 3*a+n<x) (u : x≤4*a)
    (g : ∀ z,2≤z → z≤n → P (4*a+z) → (∀ r,2≤r → r<z → ¬P (4*a+r)) → z%2=0) :
    ¬goodAt a c off P x := h.withGuard s (shells s) x l u g

#print axioms Lower.whole

end Shore
end
end Screen.Coast.Narrow
