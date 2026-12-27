import NearLineMiddlePassCanSpec
namespace NearPass.Index
open Interval NearRim Band Fold
noncomputable section
variable {a c x y i j l r z b t h m n : Nat} {P Q : Board}
set_option maxHeartbeats 1300000


def DryLaw (a c : Nat) := ∀ {P i}, Deck a c i P → k a c+3≤i → ¬P (3*a-1) →
    pop P (3*a+1) (3*a+(c-2))%2=1 → ¬Bad a c P → Loss a c off P


end
end NearPass.Index
