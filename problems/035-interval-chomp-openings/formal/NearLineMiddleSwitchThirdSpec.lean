import NearLineMiddleSwitchOddSpec
namespace NearPass.Switch
open Interval NearRim Hall Band
noncomputable section
variable {a c i j t b l m r x y z d w v h q : Nat} {P Q : Board} {I : Mark}
set_option maxHeartbeats 1000000

structure Third (a c h y r : Nat) (P : Board) extends Anchor.Spine.Packet a c r P where
  low : 3≤h
  odd : h%2=1
  span : h+3≤y
  even : y%2=0
  top : y≤c-4
  pos : 1≤r
  before : r=h ∨ r+4≤h
  parity : r%2=1
  start : pairs P (a+r) (a+(h-2))
  guardB : P (a+(h-2)) ∧ P (a+(h-1))
  gap : ¬P (a+r)
  first : ¬P (a+h)
  mid : pairs P (a+(h+1)) (a+(y-2))
  pre : P (a+(y-2)) ∧ P (a+(y-1))
  second : ¬ P (a+y)
  endB : pairs P (a+(y+1)) (a+(c-3))
  stock : (∀ i,c-3≤i → i<a → P (a+i)) ∨ Anchor.far a c P=0
  d0 : ¬P (3*a)
  line : pairs P (3*a+1) (3*a+min r (h-2))
  tag : r=h → P (3*a+(h-2)) ∧ ¬P (3*a+(h-1))

def OddExit (a c : Nat) := ∀ {h y r P x}, Third a c h y r P →
  0<x → x<r → x%2=1 → ¬goodAt a c off P (2*a+x)
end
end NearPass.Switch
