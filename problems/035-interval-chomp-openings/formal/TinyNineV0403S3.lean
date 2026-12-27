import TinyNineV0403Data
open Interval.Rotor (Form Fits Matrix norm)
namespace Interval.Crank.Nine.V0403
open Interval.Rotor.Verify (Space Hop every subcheck base upto)
open Interval.Crank.Verify
set_option maxHeartbeats 0
set_option maxRecDepth 500000
theorem ok16 : node model 4 3 B04 B03 R J 16 := by unfold node; decide +kernel
theorem ok17 : node model 4 3 B04 B03 R J 17 := by unfold node; decide +kernel
theorem ok18 : node model 4 3 B04 B03 R J 18 := by unfold node; decide +kernel
theorem ok19 : node model 4 3 B04 B03 R J 19 := by unfold node; decide +kernel
theorem ok20 : node model 4 3 B04 B03 R J 20 := by unfold node; decide +kernel
theorem ok21 : node model 4 3 B04 B03 R J 21 := by unfold node; decide +kernel
theorem ok22 : node model 4 3 B04 B03 R J 22 := by unfold node; decide +kernel
end Interval.Crank.Nine.V0403
