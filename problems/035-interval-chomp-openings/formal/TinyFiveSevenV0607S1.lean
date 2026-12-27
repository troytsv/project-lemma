import TinyFiveSevenV0607Data
namespace Interval.Rotor.Seven.V0607
open Verify
set_option maxHeartbeats 0
set_option maxRecDepth 500000
theorem ok23 : node model 6 7 B06 B06 R J 23 := by unfold node; decide +kernel
theorem ok24 : node model 6 7 B06 B06 R J 24 := by unfold node; decide +kernel
theorem ok25 : node model 6 7 B06 B06 R J 25 := by unfold node; decide +kernel
theorem ok26 : node model 6 7 B06 B06 R J 26 := by unfold node; decide +kernel
theorem ok27 : node model 6 7 B06 B06 R J 27 := by unfold node; decide +kernel
end Interval.Rotor.Seven.V0607
