import TinyNineV0203Data
open Interval.Rotor (Form Fits Matrix norm)
namespace Interval.Crank.Nine.V0203
open Interval.Rotor.Verify (Space Hop every subcheck base upto)
open Interval.Crank.Verify
set_option maxHeartbeats 0
set_option maxRecDepth 500000
theorem ok11 : node model 2 3 B02 B02 R J 11 := by unfold node; decide +kernel
theorem ok12 : node model 2 3 B02 B02 R J 12 := by unfold node; decide +kernel
theorem ok13 : node model 2 3 B02 B02 R J 13 := by unfold node; decide +kernel
theorem ok14 : node model 2 3 B02 B02 R J 14 := by unfold node; decide +kernel
theorem ok15 : node model 2 3 B02 B02 R J 15 := by unfold node; decide +kernel
theorem ok16 : node model 2 3 B02 B02 R J 16 := by unfold node; decide +kernel
theorem ok17 : node model 2 3 B02 B02 R J 17 := by unfold node; decide +kernel
theorem ok18 : node model 2 3 B02 B02 R J 18 := by unfold node; decide +kernel
theorem ok19 : node model 2 3 B02 B02 R J 19 := by unfold node; decide +kernel
theorem ok20 : node model 2 3 B02 B02 R J 20 := by unfold node; decide +kernel
theorem ok21 : node model 2 3 B02 B02 R J 21 := by unfold node; decide +kernel
theorem ok22 : node model 2 3 B02 B02 R J 22 := by unfold node; decide +kernel
theorem ok23 : node model 2 3 B02 B02 R J 23 := by unfold node; decide +kernel
end Interval.Crank.Nine.V0203
