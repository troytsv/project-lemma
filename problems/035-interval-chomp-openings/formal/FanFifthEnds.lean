import FanFifthAAll
import GapPassTiny
import GapPassBig
import ZeroPassShear
import EdgeFifthShift
namespace Screen.DuoPass.FanFifth
open Interval Current.Wide.Arch
noncomputable section
variable {a c r m i j k u v x y : Nat} {P Q : Board}

open Coast
set_option maxHeartbeats 1200000
set_option maxRecDepth 5000

open Current.Wide.Arch.Profile Current.Wide.Arch.CrestRead Current.Wide.Arch.CrestPass
open EdgeFifth.Solo
open FifthHigh FifthHigh.ZeroRead

theorem ends (s : Layers.Params a c r m) (h:10≤m) (w:3*m≤r)
    (i:Nat) (g:i=m-1 ∨ i=m-2) :
    Lower a c m (upon a c (endShape a m i)) (endMove a m i) := by
  have sz:=Coast.bounds s h w
  exact Ends.returns s h w (shear sz) (Ends.lateDone sz)
    (Ends.earlyDone sz ⟨fun {_}=>tinyFour sz,fun {_ _}=>bigFour sz⟩) i g

#print axioms ends
end
end Screen.DuoPass.FanFifth
