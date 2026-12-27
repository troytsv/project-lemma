import TinyNineV0505Data
open Interval.Rotor (Form Fits Matrix norm)
namespace Interval.Crank.Nine.V0505
open Interval.Rotor.Verify (Space Hop every subcheck base upto)
open Interval.Crank.Verify
set_option maxHeartbeats 0
set_option maxRecDepth 500000
theorem ok12 : node model 5 5 B05 B05 R J 12 := by unfold node; decide +kernel
theorem ok13 : node model 5 5 B05 B05 R J 13 := by unfold node; decide +kernel
theorem ok14 : node model 5 5 B05 B05 R J 14 := by unfold node; decide +kernel
theorem ok15 : node model 5 5 B05 B05 R J 15 := by unfold node; decide +kernel
theorem ok16 : node model 5 5 B05 B05 R J 16 := by unfold node; decide +kernel
theorem ok17 : node model 5 5 B05 B05 R J 17 := by unfold node; decide +kernel
end Interval.Crank.Nine.V0505
