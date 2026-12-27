import CoastPassLightJoin
import ZeroPassSeal
namespace Screen.DuoPass.Y.Jump
open Interval Current.Wide.Arch Screen.Coast Screen.Coast.Narrow
open Current.Wide.Arch.Profile Current.Wide.Arch.CrestRead Current.Wide.Arch.CrestPass
noncomputable section
variable {a c k m i j r x y z t b : Nat} {P Q W : Board}
set_option maxHeartbeats 3000000
set_option maxRecDepth 4000

theorem light (s : Bounds a c k m) (d : Base a c k m) : Light a c k m :=
  lightOf s d (fun f=>Screen.DuoPass.FifthHigh.«seal» s f)

#print axioms light
end
end Screen.DuoPass.Y.Jump
