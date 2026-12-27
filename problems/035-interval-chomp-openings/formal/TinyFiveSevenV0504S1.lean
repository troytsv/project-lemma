import TinyFiveSevenV0504Data
namespace Interval.Rotor.Seven.V0504
open Verify
set_option maxHeartbeats 0
set_option maxRecDepth 500000
theorem ok19 : node model 5 4 B05 B04 R J 19 := by unfold node; decide +kernel
theorem ok20 : node model 5 4 B05 B04 R J 20 := by unfold node; decide +kernel
theorem ok21 : node model 5 4 B05 B04 R J 21 := by unfold node; decide +kernel
theorem ok22 : node model 5 4 B05 B04 R J 22 := by unfold node; decide +kernel
theorem ok23 : node model 5 4 B05 B04 R J 23 := by unfold node; decide +kernel
theorem ok24 : node model 5 4 B05 B04 R J 24 := by unfold node; decide +kernel
theorem ok25 : node model 5 4 B05 B04 R J 25 := by unfold node; decide +kernel
theorem ok26 : node model 5 4 B05 B04 R J 26 := by unfold node; decide +kernel
theorem ok27 : node model 5 4 B05 B04 R J 27 := by unfold node; decide +kernel
end Interval.Rotor.Seven.V0504
