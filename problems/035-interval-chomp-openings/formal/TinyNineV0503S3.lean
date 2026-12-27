import TinyNineV0503Data
open Interval.Rotor (Form Fits Matrix norm)
namespace Interval.Crank.Nine.V0503
open Interval.Rotor.Verify (Space Hop every subcheck base upto)
open Interval.Crank.Verify
set_option maxHeartbeats 0
set_option maxRecDepth 500000
theorem ok33 : node model 5 3 B05 B03 R J 33 := by unfold node; decide +kernel
theorem ok34 : node model 5 3 B05 B03 R J 34 := by unfold node; decide +kernel
theorem ok35 : node model 5 3 B05 B03 R J 35 := by unfold node; decide +kernel
end Interval.Crank.Nine.V0503
