import NearLineMiddleRidgeOneClose
import NearLineMiddleAnchorGapHandle
namespace NearPass.Index
open Interval NearRim Hall Band
noncomputable section
variable {a c i j t b l m r x y z d w v h q : Nat} {P Q : Board} {I : Mark}
set_option maxHeartbeats 1000000

theorem handles (s : Size a c) : Handles a c := by
  intro P x b t g
  by_cases e : x=2
  · subst x;exact Anchor.Gap.useFront s (handleFront s g)
  exact Anchor.Gap.handled s (lowLaw s) (Table.highRule s) (common s).hall
    (Table.shortRule s) (Table.prot s) (Table.double s) (Table.origin s) (by omega) t g

theorem ridgeOne (s : Size a c) (sw : Hinge.GuardedLaw a c)
    (cl : Canopies a c) (u : Ridge a c h P) : Loss a c off P :=
  u.loss s sw (handles s) cl

#print axioms handles
#print axioms ridgeOne
end
end NearPass.Index
