import DuoPassJGuard
namespace Screen.DuoPass.Y.Jump
open Interval Current.Wide.Arch Current.Wide.Arch.CrestPass
open Current.Wide.Arch.Profile Current.Wide.Arch.CrestRead
noncomputable section
variable {a c k m i j x y t s b : Nat} {P Q : Board}
set_option maxRecDepth 5000
set_option maxHeartbeats 1200000

open Screen.Coast Cycle
variable {r z u v : Nat} {W : Board}

structure Frame (a k m j : Nat) (P : Board) : Prop where
  lower : 3≤j
  upper : j<m
  odd : j%2=1
  q2 : P (3*a+2)
  miss : ¬P (3*a+j)
  nextP : P (3*a+(j+1))
  lo : ∀ z, 3≤z → z<m → z%2=1 → z≠j → (P (3*a+z) ↔ P (3*a+z+1))
  hi : ∀ z, 4≤z → z≤m → z%2=0 → (P (3*a+k+z) ↔ P (3*a+k+z+1))
  mid : ∀ z, m<z → z≤k+3 → P (3*a+z)

def Arc (a k m j : Nat) (P : Board) :=
  ∃ i, j<i ∧ i≤m ∧ ∀ z, i≤z → z≤k+i → P (3*a+z)

def Short (a c : Nat) (P : Board) :=
  Room a c (3*a) P ∧ P (3*a) ∧ ¬P (3*a+1) ∧ (∀ z, P z → z≤4*a)

structure Base (a c k m : Nat) : Prop where
  plain : ∀ {j P}, Short a c P → Frame a k m j P → Arc a k m j P → Loss a c off P
  hit : ∀ {j P W x}, Short a c P → Frame a k m j W → 2≤x → x<k+m → W (3*a+x) →
    (∀ z, 2≤z → z≤a → (P (3*a+z) ↔ W (3*a+z) ∧ z≠x ∧ z≠m+1)) →
    (∃ i, j<i ∧ i≤m ∧ (x<i ∨ k+i<x) ∧ ∀ z, i≤z → z≤k+i → W (3*a+z)) →
    Loss a c off P
  edge : ∀ {j P W x}, Short a c P → Frame a k m j W → (x=k+m ∨ x=a) → x≠k+j+1 →
    (∀ z, k<z → z≤a → W (3*a+z)) →
    (∀ z, 2≤z → z≤a → (P (3*a+z) ↔ W (3*a+z) ∧ z≠x ∧ z≠k+j+1)) →
    Loss a c off P

def Light (a c k m : Nat) := ∀ {j P}, Room a c (3*a) P → P (3*a) → ¬P (3*a+1) →
    (∀ z, P z → z≤4*a ∨ (4*a+k+(j+1)≤z ∧ z<5*a)) →
    Frame a k m j P → Arc a k m j P → pop P (4*a+k+3) (5*a)%2=0 →
    Loss a c off P

end
end Screen.DuoPass.Y.Jump

