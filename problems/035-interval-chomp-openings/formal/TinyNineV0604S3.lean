import TinyNineV0604Data
open Interval.Rotor (Form Fits Matrix norm)
namespace Interval.Crank.Nine.V0604
open Interval.Rotor.Verify (Space Hop every subcheck base upto)
open Interval.Crank.Verify
set_option maxHeartbeats 0
set_option maxRecDepth 500000
theorem ok31 : node model 6 4 B06 B04 R J 31 := by unfold node; decide +kernel
theorem ok32 : node model 6 4 B06 B04 R J 32 := by unfold node; decide +kernel
theorem ok33 : node model 6 4 B06 B04 R J 33 := by unfold node; decide +kernel
theorem ok34 : node model 6 4 B06 B04 R J 34 := by unfold node; decide +kernel
theorem ok35 : node model 6 4 B06 B04 R J 35 := by unfold node; decide +kernel
end Interval.Crank.Nine.V0604
