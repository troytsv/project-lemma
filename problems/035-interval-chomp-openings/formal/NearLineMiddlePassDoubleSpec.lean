import NearLineMiddlePassDoubleCount
namespace NearPass.Index
open Interval NearRim Band Fold
noncomputable section
variable {a c x y i j l r z b t h m n : Nat} {P Q : Board}
set_option maxHeartbeats 1300000


structure Strip (a c q l r : Nat) (P : Board) : Prop extends Frame a c P where
  start : 1≤q
  odd : q%2=1
  left : q≤l
  mid : l<r
  right : r<c-2
  guard : ¬Special c l r
  row : ∀ i, i<a → (P (a+i) ↔ i≠c-1 ∧ i≠c-1+q)
  cols : ∀ z, 2*a≤z → z<3*a → (P z ↔ z<2*a+(c-1))
  strip : ∀ z, 3*a≤z → (P z ↔ 3*a+q≤z ∧ z<3*a+(c-2) ∧ z≠3*a+l ∧ z≠3*a+r)

def StripEarly (a c : Nat) := ∀ {q l r P y}, Strip a c q l r P → 2≤y → y<c-2 → y%2=0 →
  Quiet a c P (a+y)
def DoubleEarly (a c : Nat) := ∀ {i l r P y}, Double a c i l r P → ¬Special c l r →
  2≤y → y<c-2 → y%2=0 → Quiet a c P (a+y)


end
end NearPass.Index
