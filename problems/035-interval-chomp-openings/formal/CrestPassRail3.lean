import CrestPassOdd
import CoastPassBare
import ZeroPassNorth
namespace Screen.DuoPass.FifthHigh
open Interval Layers Current.Wide.Arch
noncomputable section
variable {a c r m i b j x y k u v : Nat} {P : Board}
set_option maxHeartbeats 1500000
open Current.Wide.Arch.CrestPass
open Screen.Coast


structure Shelf3 (a c k m : Nat) (P : Board) : Prop where
  f : Room a c (3*a) P
  zero : P (3*a)
  first : ¬P (3*a+1)
  second : ¬P (3*a+3)
  mid : ∀ i, m<i → i≤k → P (3*a+i)
  cap : ∀ x, P x → 4*a≤x → 4*a+k<x ∧ x<5*a
  low : hs a P %2 = 0
  high : ys a k P %2 = 0


def Last3 (a c k m : Nat) : Prop :=
  ∀ P, Shelf3 a c k m P → Night a k m P → ¬goodAt a c off P (3*a-1)

end
end Screen.DuoPass.FifthHigh
