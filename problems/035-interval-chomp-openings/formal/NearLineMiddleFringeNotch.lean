import NearLineMiddleFringeSpec
namespace NearPass.Index
open Interval NearRim Hall Band Anchor Two
noncomputable section
variable {a c x y i j l r z p h b t w u v m e : Nat} {P Q R : Board}
set_option maxHeartbeats 1800000
set_option maxRecDepth 4500


structure Notch (a c l : Nat) (P : Board) : Prop extends Frame a c P where
  lo : 3≤l
  odd : l%2=1
  hi : l≤c-7
  row : ∀ z,a≤z → z<2*a → (P z ↔ z≠a+(c-3) ∧ z≠a+(c-1))
  left : ∀ z,2*a≤z → z<3*a → (P z ↔ z<2*a+(c-3) ∧ z≠2*a+l)
  high : ∀ z,3*a≤z → (P z ↔ 3*a+1≤z ∧ z<3*a+(l-1))

def NotchLaw (a c : Nat) := ∀ {l P}, Notch a c l P → Loss a c off P

end
end NearPass.Index
