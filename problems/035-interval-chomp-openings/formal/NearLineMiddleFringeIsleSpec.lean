import NearLineMiddlePassIsleSpec
namespace NearPass.Index
open Interval NearRim Hall Band Anchor Two
noncomputable section
variable {a c x y i j l r z p h b t w u v m e : Nat} {P Q R : Board}
set_option maxHeartbeats 1800000
set_option maxRecDepth 4500


structure H6 (a c i u t : Nat) (P : Board) : Prop extends IsleSix a c i P where
  gap : ¬P (3*a)
  pos : 1≤u
  oddU : u%2=1
  sep : u+4≤t
  inner : Inner c t
  before : pairs P (3*a+1) (3*a+u)
  tail : ∀ z,3*a+u≤z → z<3*a+(c-2) → (P z ↔ z≠3*a+(u+1) ∧ z≠3*a+t)

def H6Law (a c : Nat) := ∀ {i u t P}, H6 a c i u t P → Loss a c off P

end
end NearPass.Index
