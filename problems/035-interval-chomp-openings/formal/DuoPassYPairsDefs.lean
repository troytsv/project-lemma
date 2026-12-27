import DuoPassYPairs
namespace Screen.DuoPass.Y
open Interval Current.Wide.Arch Current.Wide.Arch.CrestPass
open Current.Wide.Arch.Profile Current.Wide.Arch.CrestRead
noncomputable section
variable {a c k m i j x y t s b : Nat} {P Q : Board}
set_option maxRecDepth 5000
set_option maxHeartbeats 1200000


open Screen.Coast
variable {W : Board}

def Covers (a k m : Nat) (P : Board) := ∃ i, 3≤i ∧ i≤m ∧
  ∀ z, i≤z → z≤k+i → P (3*a+z)

def Punched (a k m : Nat) (P : Board) :=
  ∃ W : Board, Pairs a k m W ∧ ∃ j, 3≤j ∧ j≤a ∧ W (3*a+j) ∧
    ∀ z, 3≤z → z≤a → (P (3*a+z) ↔ W (3*a+z) ∧ z≠j)

structure NoY (a c k m : Nat) : Prop where
  smooth : ∀ {P}, Room a c (3*a) P → P (3*a) → ¬P (3*a+1) → ¬P (3*a+2) →
    (∀ z, P z → z≤4*a) → Pairs a k m P → Covers a k m P → Loss a c off P
  rough : ∀ {P W}, Room a c (3*a) P → P (3*a) → ¬P (3*a+1) → ¬P (3*a+2) →
    (∀ z, P z → z≤4*a) → Punched a k m W → Covers a k m W →
    (∀ z, 3≤z → z≤a → (P (3*a+z) ↔ W (3*a+z) ∧ z≠m+1)) → Loss a c off P

structure EvenY (a c k m : Nat) : Prop where
  smooth : ∀ {P}, Room a c (3*a) P → P (3*a) → ¬P (3*a+1) → ¬P (3*a+2) →
    (∀ z, P z → z≤4*a ∨ (4*a+k+3≤z ∧ z<5*a)) → Pairs a k m P → Covers a k m P →
    pop P (4*a+k+3) (5*a)%2=0 → Loss a c off P
  rough : ∀ {P}, Room a c (3*a) P → P (3*a) → P (3*a+1) → ¬P (3*a+2) →
    (∀ z, P z → z≤4*a ∨ (4*a+k+3≤z ∧ z<5*a)) → Punched a k m P →
    pop P (4*a+k+3) (5*a)%2=0 → Loss a c off P


end
end Screen.DuoPass.Y

