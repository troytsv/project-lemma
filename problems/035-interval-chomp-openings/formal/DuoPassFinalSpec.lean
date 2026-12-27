import DuoPassTipDone
import DuoPassStop
namespace Screen.DuoPass.Final
open Interval Current.Wide.Arch Current.Wide.Arch.CrestPass
open Current.Wide.Arch.Profile Current.Wide.Arch.CrestRead
noncomputable section
variable {a c k m i j x y t s b r z u v : Nat} {P Q W : Board}
set_option maxRecDepth 5000
set_option maxHeartbeats 2400000
open Screen.Coast Layers

structure Lane (a c m : Nat) (P : Board) : Prop where
  f : Room a c (4*a+1) P
  x : P (4*a+1)
  two : ¬P (4*a+2)
  full : ∀ z,4*a+m≤z → z≤5*a+1 → P z
  last : P (6*a-1)
  top : ∀ z,P z → z≤5*a+1 ∨ z=6*a-1
  e : pop P (4*a+3) (4*a+m)%2=0

def Early (a c m : Nat) : Prop := ∀ {P}, Lane a c m P →
  ∀ y, (3*a<y ∧ y≤3*a+m) ∨ (4*a-m≤y ∧ y<4*a) → ¬goodAt a c off P y

def High (a c m : Nat) : Prop := ∀ {P}, Lane a c m P →
  ∀ x, 4*a+m≤x → x≤5*a → ¬goodAt a c off P x

end
end Screen.DuoPass.Final
