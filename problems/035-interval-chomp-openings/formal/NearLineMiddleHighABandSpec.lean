import NearLineMiddlePassShell
namespace NearPass.Band
open Interval NearRim
noncomputable section
variable {a c i j x y z b r t : Nat} {P : Board}

def MiddleLaw (a c : Nat) := ∀ {j P}, Frame a c P → c-2≤j → j<k a c →
  (∀ i, i<a → (P (a+i) ↔ i≠j)) →
  (∀ i, i<c-2 → P (2*a+i)) →
  (∀ z, P z → z<2*a+j ∨ 3*a+(j-(c-1))≤z ∧ z<3*a+j) →
  T a P a%2=0 → pop P (3*a) (3*a+(c-2))%2=0 →
  pop P (3*a+(c-2)) (3*a+j)%2=0 → Loss a c off P
end
end NearPass.Band
