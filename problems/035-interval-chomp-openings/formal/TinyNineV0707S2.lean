import TinyNineV0707Data
open Interval.Rotor (Form Fits Matrix norm)
namespace Interval.Crank.Nine.V0707
open Interval.Rotor.Verify (Space Hop every subcheck base upto)
open Interval.Crank.Verify
set_option maxHeartbeats 0
set_option maxRecDepth 500000
theorem ok14 : node model 7 7 B07 B07 R J 14 := by unfold node; decide +kernel
theorem ok15 : node model 7 7 B07 B07 R J 15 := by unfold node; decide +kernel
theorem ok16 : node model 7 7 B07 B07 R J 16 := by unfold node; decide +kernel
theorem ok17 : node model 7 7 B07 B07 R J 17 := by unfold node; decide +kernel
theorem ok18 : node model 7 7 B07 B07 R J 18 := by unfold node; decide +kernel
theorem ok19 : node model 7 7 B07 B07 R J 19 := by unfold node; decide +kernel
end Interval.Crank.Nine.V0707
