import NearLineMiddleHallBand
namespace NearPass
open Interval NearRim
noncomputable section
variable {a c x i b v : Nat} {P : Board}


structure AtZero (a c : Nat) (P : Board) extends Frame a c P where
  zero : P a
  last : ¬ P (2*a-1)
  origin : P (2*a)
  bound : ∀ z, P z → z<3*a
  gap : ∀ z, P z → 2*a<z → 2*a+k a c≤z

structure OriginLaw (a c : Nat) : Prop where
  far : ∀ {P b}, Frame a c P → (∀ z, P z → z<3*a) → Hall.Far a c P →
    above a P%2=0 → Hall.F a c P%2=0 → MinB a P b → b%2=0 → Loss a c off P
  even : ∀ {P}, AtZero a c P → above a P%2=0 → ¬Loss a c off P
  odd : ∀ {P b}, AtZero a c P → above a P%2=1 → Hall.F a c P%2=1 →
    MinB a (cut a c P a) b → b%2=0 → Loss a c off P
  exit : ∀ {P m}, Frame a c P → P a → (P (a+1) → P (a+2)) →
    ¬P (2*a-1) → P (2*a) → above a P%2=0 → m≤c-2 →
    (∀ z, P z → z<3*a) → (∀ z, P z → 2*a≤z → z<2*a+m ∨ 2*a+k a c+m≤z) →
    HallMate a m P → pop P (2*a+1) (2*a+m)%2=0 → ¬Loss a c off P

end
end NearPass
