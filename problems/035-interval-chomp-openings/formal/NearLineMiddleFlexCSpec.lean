import NearLineMiddlePassDouble
import NearLineMiddleFringeReserveSpec
namespace NearPass.Index
open Interval NearRim Band Fold
noncomputable section
variable {a c x y i j l r z b t h m n w : Nat} {P Q R : Board}
set_option maxHeartbeats 1900000

def FlexCLaw (a c : Nat) := ∀ {P i t}, Deck a c i P → k a c+3≤i → ¬Bad a c P →
    (¬P (3*a-1) ∧ pop P (3*a+1) (3*a+(c-2))%2=1 ∨
      P (3*a-1) ∧ pop P (3*a+1) (3*a+(c-2))%2=0 ∧ i=a-4) →
    t<c-2 → Quiet a c P (2*a+t)

end
end NearPass.Index
