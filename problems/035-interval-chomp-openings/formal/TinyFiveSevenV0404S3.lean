import TinyFiveSevenV0404Data
namespace Interval.Rotor.Seven.V0404
open Verify
set_option maxHeartbeats 0
set_option maxRecDepth 500000
theorem ok24 : node model 4 4 B04 B04 R J 24 := by unfold node; decide +kernel
theorem ok25 : node model 4 4 B04 B04 R J 25 := by unfold node; decide +kernel
theorem ok26 : node model 4 4 B04 B04 R J 26 := by unfold node; decide +kernel
theorem ok27 : node model 4 4 B04 B04 R J 27 := by unfold node; decide +kernel
end Interval.Rotor.Seven.V0404
