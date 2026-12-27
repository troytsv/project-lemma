import NearLineFansCut
import NearLineFansNoseEnd
import NearLineMiddleSwitchHinge
import NearLineMiddleAnchorGapHandle
import NearLineMiddleAnchorPenActive
namespace NearPass.Fans
open Interval NearRim
noncomputable section
variable {a c n m t x y i j l r z b h p k' u v w : Nat} {P Q : Board}
set_option maxHeartbeats 1500000
set_option maxRecDepth 4200

open Index.Early Band

theorem nearFront (s : Size a c) : Anchor.Gap.FrontLaw a c :=
  Anchor.Gap.frontP s (lowLaw s) (Table.highRule s) (common s).hall (Table.shortRule s)
    (Table.prot s) (Table.double s) (Table.origin s)

theorem givenFlat (s : Size a c) (flat : FlatReturn a c) : CloseCut a c := by
  have pr := Anchor.Pen.law s (lowLaw s) (Table.highRule s) (common s).hall (Table.shortRule s)
    (Table.double s) (Table.origin s)
  exact cutOfNose s (noseLaw s (Switch.guarded s) (nearFront s) pr flat) pr

#print axioms givenFlat

end
end NearPass.Fans
