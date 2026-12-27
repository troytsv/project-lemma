import TinyFiveSevenV0202Data
namespace Interval.Rotor.Seven.V0202
open Verify
set_option maxHeartbeats 0
set_option maxRecDepth 500000
theorem ok16 : node model 2 2 B02 B02 R J 16 := by unfold node; decide +kernel
theorem ok17 : node model 2 2 B02 B02 R J 17 := by unfold node; decide +kernel
theorem ok18 : node model 2 2 B02 B02 R J 18 := by unfold node; decide +kernel
theorem ok19 : node model 2 2 B02 B02 R J 19 := by unfold node; decide +kernel
theorem ok20 : node model 2 2 B02 B02 R J 20 := by unfold node; decide +kernel
end Interval.Rotor.Seven.V0202
