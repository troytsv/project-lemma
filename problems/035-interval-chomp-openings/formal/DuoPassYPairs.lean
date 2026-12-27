import DuoPassYShape
namespace Screen.DuoPass.Y
open Interval Current.Wide.Arch Current.Wide.Arch.CrestPass
open Current.Wide.Arch.Profile Current.Wide.Arch.CrestRead
noncomputable section
variable {a c k m i j x y t s b : Nat} {P Q : Board}
set_option maxRecDepth 5000
set_option maxHeartbeats 1200000


/-- Adjacent lower and upper pairs. At the right edge H_m pairs with A0. -/
structure Pairs (a k m : Nat) (P : Board) : Prop where
  lo : ∀ j, 3≤j → j<m → j%2=1 → (P (3*a+j) ↔ P (3*a+j+1))
  hi : ∀ j, 4≤j → j≤m → j%2=0 → (P (3*a+k+j) ↔ P (3*a+k+j+1))
  mid : ∀ z, m<z → z≤k+3 → P (3*a+z)

end
end Screen.DuoPass.Y

