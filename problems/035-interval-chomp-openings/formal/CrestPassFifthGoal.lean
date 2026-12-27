import CrestPassFifth
namespace Screen.DuoPass.FifthHigh
open Interval Layers Current.Wide.Arch
noncomputable section
variable {a c r m i b j x y k u v : Nat} {P : Board}
set_option maxHeartbeats 1500000


structure Desk (a c z : Nat) (P : Board) : Prop where
  f : Room a c (4*a) P
  stop : ∀ t, P t → t<5*a
  small : ∀ i, i<3 → (P (4*a+i) ↔ i=z)
  even : pop P (4*a+3) (5*a) % 2 = 0

def Fold (a k m : Nat) (P : Board) : Prop :=
  ∀ i, 4≤i → i<m → ∀ j, 3≤j → j<i → P (4*a+j) →
    (∀ t, 3≤t → t<j → ¬P (4*a+t)) → j%2=1 →
    pop P (4*a+3) (4*a+i) % 2 = 0 ∨ pop P (4*a+k+i+1) (5*a) % 2 = 0

def Flag (a k : Nat) (P : Board) : Prop :=
  P (4*a+k+3) ∨ pop P (4*a+k+3) (5*a) % 2 = 0

def Zero (a c k m : Nat) : Prop :=
  ∀ P, Desk a c 0 P → Fold a k m P → ∀ x, 3*a<x → x<4*a → ¬goodAt a c off P x

def One (a c k : Nat) : Prop :=
  ∀ P, Desk a c 1 P → Flag a k P → ∀ x, 3*a<x → x<4*a → ¬goodAt a c off P x


end
end Screen.DuoPass.FifthHigh
