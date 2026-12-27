import TinyNineV0605Data
open Interval.Rotor (Form Fits Matrix norm)
namespace Interval.Crank.Nine.V0605
open Interval.Rotor.Verify (Space Hop every subcheck base upto)
open Interval.Crank.Verify
set_option maxHeartbeats 0
set_option maxRecDepth 500000
theorem ok11 : node model 6 5 B06 B05 R J 11 := by unfold node; decide +kernel
theorem ok12 : node model 6 5 B06 B05 R J 12 := by unfold node; decide +kernel
theorem ok13 : node model 6 5 B06 B05 R J 13 := by unfold node; decide +kernel
theorem ok14 : node model 6 5 B06 B05 R J 14 := by unfold node; decide +kernel
end Interval.Crank.Nine.V0605
