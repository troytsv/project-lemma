import NearLineMiddleProtectedTwoSpec
namespace NearPass
open Interval NearRim

def Exit2Law (a c : Nat) := ∀ {P h i}, Frame a c P →
    (∀ z, a≤z → z<2*a → (P z ↔ z≠2*a-1)) →
    (∀ z, 2*a≤z → (P z ↔ z<2*a+h ∧ z≠2*a+i)) →
    (h=a-2 ∨ h=a-4) → (i=k a c-3 ∨ i=k a c-1) → Loss a c off P
end NearPass
