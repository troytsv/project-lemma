import NearLineFansFlat
import NearLineMiddleRidgeTwoFlatWin
namespace NearPass.Fans
open Interval NearRim
noncomputable section
variable {a c n m t x y i j l r z b h p k' u v w : Nat} {P Q : Board}
set_option maxHeartbeats 1500000
set_option maxRecDepth 4200

open Index.Early Band

theorem closedCut (s : Size a c) : CloseCut a c :=
  givenFlat s (fun h e b roof=>
    Index.Cliff.Flat.win s (Switch.guarded s) (nearFront s) ⟨h,e,b,roof⟩)

#print axioms closedCut

end
end NearPass.Fans
