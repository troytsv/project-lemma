import TinyFiveSevenV0403Data
namespace Interval.Rotor.Seven.V0403
open Verify
set_option maxHeartbeats 0
set_option maxRecDepth 500000
theorem ok26 : node model 4 3 B04 B03 R J 26 := by unfold node; decide +kernel
theorem ok27 : node model 4 3 B04 B03 R J 27 := by unfold node; decide +kernel
end Interval.Rotor.Seven.V0403
