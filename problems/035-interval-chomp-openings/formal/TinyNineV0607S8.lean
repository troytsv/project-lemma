import TinyNineV0607Data
open Interval.Rotor (Form Fits Matrix norm)
namespace Interval.Crank.Nine.V0607
open Interval.Rotor.Verify (Space Hop every subcheck base upto)
open Interval.Crank.Verify
set_option maxHeartbeats 0
set_option maxRecDepth 500000
theorem ok20 : node model 6 7 B06 B06 R J 20 := by unfold node; decide +kernel
theorem ok21 : node model 6 7 B06 B06 R J 21 := by unfold node; decide +kernel
theorem ok22 : node model 6 7 B06 B06 R J 22 := by unfold node; decide +kernel
theorem ok23 : node model 6 7 B06 B06 R J 23 := by unfold node; decide +kernel
theorem ok24 : node model 6 7 B06 B06 R J 24 := by unfold node; decide +kernel
theorem ok25 : node model 6 7 B06 B06 R J 25 := by unfold node; decide +kernel
theorem ok26 : node model 6 7 B06 B06 R J 26 := by unfold node; decide +kernel
theorem ok27 : node model 6 7 B06 B06 R J 27 := by unfold node; decide +kernel
theorem ok28 : node model 6 7 B06 B06 R J 28 := by unfold node; decide +kernel
theorem ok29 : node model 6 7 B06 B06 R J 29 := by unfold node; decide +kernel
theorem ok30 : node model 6 7 B06 B06 R J 30 := by unfold node; decide +kernel
theorem ok31 : node model 6 7 B06 B06 R J 31 := by unfold node; decide +kernel
end Interval.Crank.Nine.V0607
