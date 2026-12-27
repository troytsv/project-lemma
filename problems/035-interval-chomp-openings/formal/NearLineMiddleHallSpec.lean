import NearLineMiddlePassSpec
namespace NearPass
open Interval NearRim
noncomputable section
variable {a c x y z i j r m b : Nat} {P Q : Board}

set_option maxHeartbeats 1000000


def HallMate (a m : Nat) (P : Board) :=
  ∃ f : Nat → Nat, ∀ i, 0<i → i<m → P (2*a+i) → i%2=0 →
    f i<i ∧ f i%2=1 ∧ P (2*a+f i) ∧
      (∀ j, 0<j → j<m → P (2*a+j) → j%2=0 → f i=f j → i=j)

structure HallLaw (a c : Nat) : Prop where
  pure : ∀ {P}, Frame a c P → (∀ z, P z → z<2*a) →
    (Loss a c off P ↔ above a P%2=0 ∧ ∀ x, x<a → ¬goodAt a c off P x)
  near : ∀ {P}, Frame a c P → (∀ z, P z → z<2*a+k a c) →
    P a → ¬P (2*a) → above a P%2=0 → T a P a%2=0 → Loss a c off P
  hall : ∀ {m P}, Frame a c P → m≤c-2 → (∀ z, P z → z<2*a+k a c+m) →
    (∀ i, i<k a c → P (a+i)) → ¬P (2*a) → above a P%2=0 →
    T a P a%2=0 → HallMate a m P → Loss a c off P

end
end NearPass
