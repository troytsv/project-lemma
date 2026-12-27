import NearLineMiddleFringeReserveSpec
import NearLineMiddlePassCore
import NearLineMiddlePassIndexSolve
namespace NearPass.Index
open Interval NearRim Hall Band Anchor Two
noncomputable section
variable {a c x y i j l r z p h b t w u v m e : Nat} {P Q R : Board}
set_option maxHeartbeats 1800000
set_option maxRecDepth 4500


def FlexEarly (a c : Nat) := ∀ {P i t}, Fold.Core a c i P → ¬P (3*a-1) → ¬P (3*a) → ¬Bad a c P →
  pop P (3*a+1) (3*a+(c-2))%2=1 → 2≤t → t<c-2 → t%2=0 → Quiet a c P (a+t)

end
end NearPass.Index
