import NearLineMiddleAnchorSpec
import NearLineMiddleHallRows
namespace NearPass
open Interval NearRim Band

def ShiftedLaw (a c : Nat) := ∀ {P}, Frame a c P → P a →
  pairs P (a+1) (a+(c-3)) → (∀ i, c-3≤i → i<a → P (a+i)) →
  P (2*a) → pairs P (2*a+1) (2*a+(c-3)) →
  (∀ i, c-3≤i → i<k a c → ¬P (2*a+i)) → Hall.F a c P%2=0 →
  (∀ i j, i<c-3 → P (2*a+i) → j<c-1 → P (2*a+k a c+j) → i<j) →
  ¬P (3*a) → pairs P (3*a+1) (3*a+(c-3)) →
  (∀ z, P z → z<3*a+(c-3)) → Loss a c off P

end NearPass
