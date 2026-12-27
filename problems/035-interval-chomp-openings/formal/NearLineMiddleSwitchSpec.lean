import NearLineMiddlePassSpec
namespace NearPass.Switch
open Interval NearRim
noncomputable section
variable {a c i j t b l m r x y z d w v h q : Nat} {P Q : Board} {I : Mark}
set_option maxHeartbeats 1000000

structure OddHigh (a c q v : Nat) (P : Board) extends Frame a c P where
  pos : 1≤q
  odd : q%2=1
  beginAt : q+3≤v
  top : v≤c-4
  even : v%2=0
  row : ∀ z,a≤z → z<2*a → (P z ↔ z≠a+(c-1+q))
  line : ∀ z,2*a≤z → z<3*a → (P z ↔ z<2*a+(c-1+q))
  roof : ∀ z,P z → 3*a≤z → 3*a+q≤z ∧ z<3*a+(c-1+q)
  start : pop P (3*a) (3*a+(c-2))%2=1
  endAt : pop P (3*a+(c-2)) (3*a+(c-1+q))%2=1
  kind : (∀ z,3*a≤z → z<3*a+v → (P z ↔ 3*a+q+1≤z ∧ z<3*a+v-1)) ∨
    v=q+3 ∧ ∀ z,3*a≤z → z<3*a+v → (P z ↔ z=3*a+q)

def Law (a c : Nat) := ∀ {q v P}, OddHigh a c q v P → Loss a c off P
end
end NearPass.Switch
