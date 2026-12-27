import DuoPassPositive
import CrestPassShape
namespace Screen.DuoPass.Y
open Interval Current.Wide.Arch
noncomputable section
variable {a c k m i j x y t : Nat} {P Q : Board}

structure Core (a c m i : Nat) (P : Board) : Prop where
  f : Room a c (3*a) P
  low : 2≤i
  high : i≤m
  q : ∀ j, j<a → (P (3*a+j) ↔ j≠1 ∧ j≠i)
  top : P (4*a)
  stop : ∀ x, P x → x≤4*a

def North (a c k m : Nat) : Prop :=
  ∀ i P, Core a c m i P → ∀ t, i<t → t≤m →
    ∃ y, cut a c P (2*a+k+t) y ∧
      (∀ z, 4*a+k+i+1≤z → z<5*a → D a c (2*a+k+t) z ∨ D a c y z) ∧
      Loss a c off (duo a c P (2*a+k+t) y)


end
end Screen.DuoPass.Y

