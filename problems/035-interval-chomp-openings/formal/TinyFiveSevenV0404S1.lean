import TinyFiveSevenV0404Data
namespace Interval.Rotor.Seven.V0404
open Verify
set_option maxHeartbeats 0
set_option maxRecDepth 500000
theorem ok12 : node model 4 4 B04 B04 R J 12 := by unfold node; decide +kernel
theorem ok13 : node model 4 4 B04 B04 R J 13 := by unfold node; decide +kernel
theorem ok14 : node model 4 4 B04 B04 R J 14 := by unfold node; decide +kernel
theorem ok15 : node model 4 4 B04 B04 R J 15 := by unfold node; decide +kernel
theorem ok16 : node model 4 4 B04 B04 R J 16 := by unfold node; decide +kernel
theorem ok17 : node model 4 4 B04 B04 R J 17 := by unfold node; decide +kernel
end Interval.Rotor.Seven.V0404
