import TinyFiveSevenV0203Data
namespace Interval.Rotor.Seven.V0203
open Verify
set_option maxHeartbeats 0
set_option maxRecDepth 500000
theorem ok25 : node model 2 3 B02 B02 R J 25 := by unfold node; decide +kernel
theorem ok26 : node model 2 3 B02 B02 R J 26 := by unfold node; decide +kernel
theorem ok27 : node model 2 3 B02 B02 R J 27 := by unfold node; decide +kernel
end Interval.Rotor.Seven.V0203
