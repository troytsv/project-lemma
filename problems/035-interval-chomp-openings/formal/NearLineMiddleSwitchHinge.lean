import NearLineMiddleProtectedHingeGuard
import NearLineMiddleAnchorGapParcel
import NearLineMiddleAnchorGapSplit
import NearLineEdgeHingeBurst
import NearLineMiddlePassTableLast
import NearLineMiddlePassTableB
namespace NearPass.Switch
open Interval NearRim Hall Band
noncomputable section
variable {a c i j t b l m r x y z d w v h q : Nat} {P Q : Board} {I : Mark}
set_option maxHeartbeats 1000000


theorem punctures (s : Size a c) : Hinge.PunctureLaw a c :=
  Anchor.Gap.punctureLaw s (lowLaw s) (Table.highRule s) (common s).hall (Table.shortRule s)
    (Table.prot s) (Table.double s) (Table.origin s)

theorem burst (s : Size a c) : Hinge.FinalBurstLaw a c :=
  Hinge.Parcel.burst s (lowLaw s) (Table.highRule s) (common s).hall (Table.double s)
    (Anchor.Gap.oddPuncture s (lowLaw s) (Table.highRule s) (common s).hall (Table.shortRule s)
    (Table.prot s) (Table.double s) (Table.origin s)) (Table.prot s) (Table.origin s)

theorem guarded (s : Size a c) : Hinge.GuardedLaw a c :=
  Hinge.guardedLaw s (lowLaw s) (Table.highRule s) (punctures s) (burst s)

theorem shift (s : Size a c) : Hinge.ShiftLaw a c :=
  Hinge.allShift s (lowLaw s) (Table.highRule s) (punctures s) (burst s)

#print axioms guarded
#print axioms shift
end
end NearPass.Switch
