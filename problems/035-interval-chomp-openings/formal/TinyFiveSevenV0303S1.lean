import TinyFiveSevenV0303Data
namespace Interval.Rotor.Seven.V0303
open Verify
set_option maxHeartbeats 0
set_option maxRecDepth 500000
theorem ok13 : node model 3 3 B03 B03 R J 13 := by unfold node; decide +kernel
theorem ok14 : node model 3 3 B03 B03 R J 14 := by unfold node; decide +kernel
theorem ok15 : node model 3 3 B03 B03 R J 15 := by unfold node; decide +kernel
theorem ok16 : node model 3 3 B03 B03 R J 16 := by unfold node; decide +kernel
theorem ok17 : node model 3 3 B03 B03 R J 17 := by unfold node; decide +kernel
theorem ok18 : node model 3 3 B03 B03 R J 18 := by unfold node; decide +kernel
theorem ok19 : node model 3 3 B03 B03 R J 19 := by unfold node; decide +kernel
end Interval.Rotor.Seven.V0303
