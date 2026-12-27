import NearLineMiddleAnchorReserveSpec
namespace NearPass.Anchor.Reserve
open Interval NearRim Band Hall Switch
noncomputable section
variable {a c x y i j l r z p h b t w u v m e q d : Nat} {P Q : Board}
set_option maxHeartbeats 1000000

structure Brief (a c : Nat) (P : Board) extends Frame a c P where
  row : ∀ z,a≤z → z<2*a → (P z ↔ z≠a+(c-1))
  left : ∀ z,2*a≤z → z<3*a → (P z ↔ z<2*a+(c-1) ∧ z≠2*a+(c-3))
  bound : ∀ z,P z → z<3*a+(c-3)
  tail : ∃ u,u≤c-4 ∧ Run P (3*a) (3*a+u) ∧ P (3*a+u) ∧ ∀ z,3*a+u<z → ¬P z

def BriefLaw (a c : Nat) := ∀ {P}, Brief a c P → Loss a c off P
end
end NearPass.Anchor.Reserve
