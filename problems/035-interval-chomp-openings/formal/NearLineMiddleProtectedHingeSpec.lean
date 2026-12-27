import NearLineMiddlePassPairs
namespace NearPass.Hinge
open Interval NearRim Hall Band
noncomputable section
variable {a c i j t b l m r x y z d w v h q : Nat} {P Q : Board} {I : Mark}
set_option maxHeartbeats 1000000

structure Shift (a c l w : Nat) (P : Board) : Prop extends Frame a c P where
  low : 2≤w
  even : w%2=0
  lt : w<l-1
  high : l<c-2
  odd : l%2=1
  row : ∀ i,i<a → (P (a+i) ↔ i≠c-1+w)
  cols : ∀ i,i<a → (P (2*a+i) ↔ i<c-1+w ∧ i≠l)
  point : P (3*a+w)
  pairsD : pairs P (3*a+(w+2)) (3*a+(l-1))
  bound : ∀ z, P z → z<3*a ∨ z=3*a+w ∨ 3*a+(w+2)≤z ∧ z<3*a+(l-1)

def ShiftLaw (a c : Nat) := ∀ {P l w}, Shift a c l w P → Loss a c off P
def SingleLaw (a c : Nat) := ∀ {P l w}, Shift a c l w P → (∀ z, P z → z≤3*a+w) → Loss a c off P
def EndLaw (a c : Nat) := ∀ {P w}, Shift a c (c-3) w P → Loss a c off P
end
end NearPass.Hinge
