import ZeroPassTideDebt
import FanFifthETri
import FanFifthEFive
import MiddleFringeBack
import MiddleFringeLowJ
import FanFifthEFrame
import CoastPassHPort
namespace Screen.DuoPass.FifthHigh
open Interval Layers Current.Wide.Arch Current.Wide.Arch.Profile Current.Wide.Arch.CrestRead Current.Wide.Arch.CrestPass
open Screen.Coast Screen.Coast.Narrow
noncomputable section
variable {a c k n m i j r x y z t b u v : Nat} {P Q W : Board}
set_option maxHeartbeats 3800000
set_option maxRecDepth 5000

theorem shearFrom (s:Bounds a c k m) (guard:Film.High.NestLaw a c k m) :
    FanFifth.Ends.Shear a c k m := by
  intro i j P b l u f top
  by_cases d:j=3
  · subst j
    exact iff_of_true (FanFifth.tri s b f top (Tide.debt s guard b f top)
      (Screen.Coast.backShear s b f top)) rfl
  by_cases r:j<5
  · exact iff_of_false (Screen.Coast.smallShear s b (by omega) f top) d
  exact iff_of_false (FanFifth.largeShear s b (by omega) u f top) d
#print axioms shearFrom

theorem shear (s:Bounds a c k m) : FanFifth.Ends.Shear a c k m :=
  shearFrom s (Film.High.nested s)

#print axioms shear
end
end Screen.DuoPass.FifthHigh
