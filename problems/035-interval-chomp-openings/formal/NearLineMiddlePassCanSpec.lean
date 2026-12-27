import NearLineMiddlePassFlexSpec
namespace NearPass.Index
open Interval NearRim Band Fold
noncomputable section
variable {a c x y i j l r z b t h m n : Nat} {P Q : Board}
set_option maxHeartbeats 1300000


def CanLaw (a c : Nat) := ∀ {P t}, Core a c (a-4) P → (∀ z,P z→z<4*a) →
    ¬P (4*a-5) → P (3*a-1) → (P (3*a-3) ↔ P (3*a-2)) →
    3≤t → t%2=1 → t≤c-7 → ¬P (3*a+(t-1)) → pairs P (3*a) (3*a+(t-1)) →
    Quiet a c P (2*a+t)

def RunLaw (a c : Nat) := ∀ {P i t}, Core a c i P → 2≤t → t<c-2 → t%2=0 →
  (∃ h,3*a+t≤h ∧ Switch.Trace P (3*a) h 3) → Quiet a c P (a+t)


end
end NearPass.Index
