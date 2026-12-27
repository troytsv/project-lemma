import NearLineMiddleAnchorExtSpec
namespace NearPass.Anchor
open Interval NearRim Band
noncomputable section
variable {a c x y i j l r z p h b t u v m e : Nat} {P Q : Board}
set_option maxHeartbeats 1000000

namespace Pen
structure Seed (a c l : Nat) (P : Board) extends Frame a c P where
  low : 0<l
  hi : l<c-3
  odd : l%2=1
  second : ∀ i, i<a → (P (a+i) ↔ a+i≠2*a-2)
  front : ∀ i, i<c-3 → (P (2*a+i) ↔ i≠l)

structure Quiet (a c l : Nat) (P : Board) extends Seed a c l P where
  even : pop P (2*a+(c-3)) (3*a-2)%2=0
  edge : P (2*a+(c-3)) → P (2*a+(c-2))
  top : P (2*a+k a c+1) → P (3*a-4) → P (3*a-5)
  bound : ∀ z, P z → z<3*a-2

structure Active (a c l i : Nat) (P : Board) extends Seed a c l P where
  left : k a c+l+2≤i
  right : i≤a-4
  parity : i%2=1
  tail : ∀ j, c-3≤j → j<a → (P (2*a+j) ↔ j<a-3 ∧ j≠i)
  even : pop P (3*a) (3*a+i)%2=0
  bound : ∀ z, P z → 3*a≤z → 3*a+k a c+l≤z ∧ z<3*a+i

structure Corner (a c l q : Nat) (P : Board) extends Frame a c P where
  low : 0<l
  hi : l<c-3
  odd : l%2=1
  start : 1≤q
  stop : q<c-2
  gap : q%2=1
  second : ∀ i, i<a → (P (a+i) ↔ i≠c-1 ∧ i≠c-1+q ∧ a+i≠2*a-2)
  row : ∀ z, 2*a≤z → (P z ↔ z<2*a+(c-1) ∧ z≠2*a+l)

structure Law (a c : Nat) : Prop where
  quiet : ∀ {P l}, Quiet a c l P → Loss a c off P
  active : ∀ {P l i}, Active a c l i P → Loss a c off P
  corner : ∀ {P l q}, Corner a c l q P → Loss a c off P
end Pen

end
end NearPass.Anchor
