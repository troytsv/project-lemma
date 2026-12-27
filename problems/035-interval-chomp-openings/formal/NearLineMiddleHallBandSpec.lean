import NearLineMiddleHallSpec
namespace NearPass
open Interval NearRim
noncomputable section
def BandOneLaw (a c : Nat) := ∀ {y P}, Frame a c P → 1≤y → y≤c-2 →
  (∀ i, i<a → (P (a+i) ↔ i≠y)) →
  (∀ z, P z → 2*a≤z → (2*a<z ∧ z<2*a+y) ∨ (2*a+k a c+y≤z ∧ z<3*a)) →
  T a P a%2=0 → HallMate a y P → Loss a c off P
end
end NearPass
