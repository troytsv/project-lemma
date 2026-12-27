import NearLineMiddleHallSpec
namespace NearPass
open Interval NearRim
noncomputable section
variable {a c i j t b l m r x y z : Nat} {P Q : Board} {I : Mark}
set_option maxHeartbeats 1000000

def EvenMate (a c r : Nat) (P : Board) := ∃ f : Nat → Nat,
  ∀ i, r≤i → i<c-2 → P (a+i) → i%2=1 →
    r≤f i ∧ f i<i ∧ f i%2=0 ∧ P (a+f i) ∧
    (∀ j, r≤j → j<c-2 → P (a+j) → j%2=1 → f i=f j → i=j)

structure ProtectedLaw (a c : Nat) : Prop where
  even : ∀ {r P}, Frame a c P → (∀ z, P z → z<2*a+(c-2)) →
    0<r → r≤c-2 → r%2=0 → (∀ i, i<r → P (2*a+i)) → ¬P (2*a+r) →
    T a P a%2=0 → above a P%2=0 → (P (2*a-1) → P (2*a-2)) → EvenMate a c r P →
    Loss a c off P
  odd : ∀ {r P}, Frame a c P → (∀ z, P z → z<2*a+(c-2)) →
    0<r → r≤c-2 → r%2=1 → (∀ i, i<r → P (2*a+i)) → ¬P (2*a+r) →
    T a P a%2=1 → above a P%2=1 → U a P (c-2)%2=0 → P (2*a-1) → P (2*a-2) →
    (∀ i, r≤i → i<c-2 → P (a+i) → (∀ j, r≤j → j<i → ¬P (a+j)) → i%2=1) →
    Loss a c off P

def ProtectedTarget (a c : Nat) := ∀ {j P}, Frame a c P → (c-2)+(c-1)≤j → j≤a-3 →
  (∀ i, i<a → (P (a+i) ↔ i≠j)) →
  (∀ i, i<c-2 → P (2*a+i)) →
  (∀ z, P z → z<2*a+j ∨ 3*a+(j-(c-1))≤z ∧ z<3*a+j) →
  (Loss a c off P ↔ T a P a%2=0 ∧ pop P (3*a) (3*a+j)%2=0)
end
end NearPass
