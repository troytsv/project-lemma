import NearLineMiddleProtectedSpec
namespace NearPass
open Interval NearRim
noncomputable section
variable {a c i j t b l m r x y z : Nat} {P Q : Board} {I : Mark}
set_option maxHeartbeats 1000000

def ExtendedELaw (a c : Nat) := ∀ {r P}, Frame a c P → (∀ z, P z → z<2*a+(c-2)) →
  0<r → r≤c-2 → r%2=0 → (∀ i, i<r → P (2*a+i)) → ¬P (2*a+r) →
  T a P a%2=0 → above a P%2=0 →
  (P (2*a-1) → ∃ j, j<c-2 ∧ P (a+k a c+j) ∧ ∀ i, P (2*a+i) → i≤j) →
  EvenMate a c r P → Loss a c off P
end
end NearPass
