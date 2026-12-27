import NearLineMiddlePassDoubleC
namespace NearPass.Index
open Interval NearRim Band Fold
noncomputable section
variable {a c x y i j l r z b t h m n : Nat} {P Q : Board}
set_option maxHeartbeats 1300000


structure Bars (a c h y : Nat) (P : Board) : Prop extends Frame a c P where
  lo : 3≤h
  odd : h%2=1
  hi : h≤c-7
  second : h<y
  oddB : y%2=1
  edge : y<c-2
  row : ∀ z, a≤z → z<2*a → (P z ↔ z≠a+h ∧ z≠a+y)
  near : ∀ z, 2*a≤z → z<2*a+k a c → (P z ↔ z<2*a+h)
  far : ∀ z, 2*a+k a c≤z → z<3*a → P z → 2*a+k a c+(y+1)≤z ∧ z<3*a-5
  block : pairs P (2*a+k a c+(y+1)) (3*a-5)
  upper : ∀ z, 3*a≤z → (P z ↔ 3*a<z ∧ z<3*a+(h-1))

def BarsLaw (a c : Nat) := ∀ {P h y}, Bars a c h y P → Loss a c off P


end
end NearPass.Index
