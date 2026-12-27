import NearLineMiddlePassIndexTable
namespace NearPass.Index
open Interval NearRim Band Fold
noncomputable section
variable {a c x y i j l r z b t h m n : Nat} {P Q : Board}
set_option maxHeartbeats 1300000


structure Cover (a c : Nat) (P : Board) : Prop extends Frame a c P where
  row : ∀ z, a≤z → z<2*a → P z
  left : ∀ z, 2*a≤z → z<2*a+k a c → (P z ↔ z≠2*a+1)
  start : P (2*a+k a c)
  high : ∀ z, P z → 3*a≤z → 3*a+k a c+1≤z ∧ z<4*a-3

structure Canopy (a c : Nat) (P : Board) : Prop extends Cover a c P where
  upper : ∀ z, 3*a-2≤z → z<3*a → ¬P z
  guard : P (2*a+k a c+1) → P (3*a-4) → P (3*a-5)
  tail : Anchor.far a c P%2=0
  even : pop P (3*a) (4*a-3)%2=0

structure Ridge (a c h : Nat) (P : Board) : Prop extends Cover a c P where
  lo : 2≤h
  hi : h≤c-4
  even : h%2=0
  init : ∀ z, 2*a+k a c≤z → z<2*a+k a c+h → P z
  rest : ∀ z, 3*a≤z → (P z ↔ 3*a+k a c+1≤z ∧ z<3*a+k a c+h)
  pairs : Band.pairs P (2*a+k a c+h) (3*a-5)
  after : h<c-4 → ((P (3*a-5) ↔ P (3*a-4)) ∧ ¬P (3*a-3) ∨
    (P (3*a-5) ↔ P (3*a-3)) ∧ ¬P (3*a-4))
  endpt : h=c-4 → ¬P (3*a-3)
  yes : P (3*a-2)
  no : ¬P (3*a-1)

structure Ridge2 (a c : Nat) (P : Board) : Prop extends Cover a c P where
  one : P (2*a+k a c+1)
  two : ¬P (2*a+k a c+2)
  shifted : Band.pairs P (2*a+k a c+3) (3*a-4)
  none : ¬P (3*a-4)
  z : P (3*a-3)
  y : ¬P (3*a-2)
  x : P (3*a-1)
  rest : ∀ z, 3*a≤z → (P z ↔ z=3*a+k a c+1)

structure CoverLaw (a c : Nat) : Prop where
  can : ∀ {P}, Canopy a c P → Loss a c off P
  ridge : ∀ {P h}, Ridge a c h P → Loss a c off P
  special : ∀ {P}, Ridge2 a c P → Loss a c off P

end
end NearPass.Index
