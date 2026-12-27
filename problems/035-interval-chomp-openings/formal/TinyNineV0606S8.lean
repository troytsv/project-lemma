import TinyNineV0606Data
open Interval.Rotor (Form Fits Matrix norm)
namespace Interval.Crank.Nine.V0606
open Interval.Rotor.Verify (Space Hop every subcheck base upto)
open Interval.Crank.Verify
set_option maxHeartbeats 0
set_option maxRecDepth 500000
theorem ok26 : node model 6 6 B06 B06 R J 26 := by unfold node; decide +kernel
theorem ok27 : node model 6 6 B06 B06 R J 27 := by unfold node; decide +kernel
theorem ok28 : node model 6 6 B06 B06 R J 28 := by unfold node; decide +kernel
theorem ok29 : node model 6 6 B06 B06 R J 29 := by unfold node; decide +kernel
theorem ok30 : node model 6 6 B06 B06 R J 30 := by unfold node; decide +kernel
theorem ok31 : node model 6 6 B06 B06 R J 31 := by unfold node; decide +kernel
theorem ok32 : node model 6 6 B06 B06 R J 32 := by unfold node; decide +kernel
theorem ok33 : node model 6 6 B06 B06 R J 33 := by unfold node; decide +kernel
theorem ok34 : node model 6 6 B06 B06 R J 34 := by unfold node; decide +kernel
theorem ok35 : node model 6 6 B06 B06 R J 35 := by unfold node; decide +kernel
end Interval.Crank.Nine.V0606
