import NearLineMiddleAnchorReserveSpec
import NearLineMiddleSwitchSpec
namespace NearPass.Index
open Interval NearRim Hall Band Anchor
noncomputable section
variable {a c x y i j l r z p h b t w u v m e : Nat} {P Q R : Board}
set_option maxHeartbeats 1800000
set_option maxRecDepth 4500


open Anchor.Reserve

def Bad (a c : Nat) (P : Board) := ∃ q v, 1≤q ∧ q%2=1 ∧ q+3≤v ∧ v≤c-4 ∧ v%2=0 ∧
  pop P (3*a+q) (3*a+(c-2))%2=1 ∧
  ((∀ z,3*a+q≤z → z<3*a+v → (P z ↔ 3*a+q+1≤z ∧ z<3*a+v-1)) ∨
   v=q+3 ∧ ∀ z,3*a+q≤z → z<3*a+v → (P z ↔ z=3*a+q))

def NoSwitch (a c : Nat) := ∀ {P q}, ¬Bad a c P → 1≤q → q<c-2 → q%2=1 →
  pop P (3*a+q) (3*a+(c-2))%2=1 →
  ∃ u,q≤u ∧ u<c-2 ∧ P (3*a+u) ∧ Run P (3*a+q) (3*a+u) ∧ Tail a c P u

end
end NearPass.Index
