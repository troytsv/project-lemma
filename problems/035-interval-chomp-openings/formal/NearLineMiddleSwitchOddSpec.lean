import NearLineMiddleAnchorGapHandle
namespace NearPass.Switch
open Interval NearRim Hall Band
noncomputable section
variable {a c i j t b l m r x y z d w v h q : Nat} {P Q : Board} {I : Mark}
set_option maxHeartbeats 1000000

structure Wide (a c h y t : Nat) (P : Board) extends Frame a c P where
  low : 3≤h
  odd : h%2=1
  span : h+3≤y
  even : y%2=0
  lt : y<t
  top : t<c-2
  prefixB : ∀ i,i<h → P (a+i)
  first : ¬P (a+h)
  mid : pairs P (a+(h+1)) (a+(y-2))
  pre : P (a+(y-2)) ∧ P (a+(y-1))
  second : ¬ P (a+y)
  endB : pairs P (a+(y+1)) (a+(c-3))
  high : ∀ z,a+(c-3)≤z → z<2*a → (P z ↔ z≠a+k a c+t ∧ z≠2*a-1)
  near : ∀ z,2*a≤z → z<2*a+k a c → (P z ↔ z<2*a+h)
  far : ∀ z,2*a+k a c≤z → P z → 2*a+k a c+y≤z ∧ z<2*a+k a c+t
  count : Anchor.far a c P%2=1

def WideLaw (a c : Nat) := ∀ {h y t P}, Wide a c h y t P → Loss a c off P
end
end NearPass.Switch
