import DuoPassYJoin
namespace Screen.DuoPass.Y.Jump
open Interval Current.Wide.Arch Current.Wide.Arch.CrestPass
open Current.Wide.Arch.Profile Current.Wide.Arch.CrestRead
noncomputable section
variable {a c k m i j x y t s b : Nat} {P Q : Board}
set_option maxRecDepth 5000
set_option maxHeartbeats 1200000

open Screen.Coast Cycle
variable {r z u v : Nat} {W : Board}

def EndGuard (a c m : Nat) :=
  ∀ {P}, Room a c (3*a) P → ∀ j t, 3≤j → j<m → j%2=1 → t%2=0 → 2≤t → t<j →
    (∀ z, z≤t → P (3*a+z)) →
    (∀ z, 3≤z → z<j → z%2=1 → (P (3*a+z) ↔ P (3*a+z+1))) →
    (∀ z, j≤z → z<a → (P (3*a+z) ↔ z≠j ∧ z≠m+1)) →
    (∀ z, P (4*a+z) ↔ 1≤z ∧ z≤t ∧ z≠2) → ¬goodAt a c off P (3*a+1)

end
end Screen.DuoPass.Y.Jump

