import ZeroPassBranchDone
import TiltLast
namespace Screen.DuoPass.FifthHigh
open Interval Layers Current.Wide.Arch Current.Wide.Arch.Profile Current.Wide.Arch.CrestRead Current.Wide.Arch.CrestPass
open Screen.Coast Screen.Coast.Narrow
noncomputable section
variable {a c k n m i j r x y z t b u v : Nat} {P Q W : Board}
set_option maxHeartbeats 3800000
set_option maxRecDepth 5000

theorem Slant.last (s : Bounds a c k m) : Slant.Last a c k m := by
  intro P j g e h u v o
  exact tiltLast s g.f g.q0 g.mid g.a0 e h u v g.miss g.cap o

theorem shearOdd (s : Bounds a c k m) : Shear.Odd a c k m :=
  Shear.fromLast s (Slant.last s)

theorem Shear.Gaps.win (s : Bounds a c k m) (h : Shear.Gaps a c k m j P) :
    Loss a c off P := h.loss s (shearOdd s)

#print axioms Slant.last
#print axioms shearOdd
#print axioms Shear.Gaps.win
end
end Screen.DuoPass.FifthHigh
