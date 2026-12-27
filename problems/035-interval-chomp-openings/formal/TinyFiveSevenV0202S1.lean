import TinyFiveSevenV0202Data
namespace Interval.Rotor.Seven.V0202
open Verify
set_option maxHeartbeats 0
set_option maxRecDepth 500000
theorem ok11 : node model 2 2 B02 B02 R J 11 := by unfold node; decide +kernel
theorem ok12 : node model 2 2 B02 B02 R J 12 := by unfold node; decide +kernel
theorem ok13 : node model 2 2 B02 B02 R J 13 := by unfold node; decide +kernel
theorem ok14 : node model 2 2 B02 B02 R J 14 := by unfold node; decide +kernel
theorem ok15 : node model 2 2 B02 B02 R J 15 := by unfold node; decide +kernel
end Interval.Rotor.Seven.V0202
