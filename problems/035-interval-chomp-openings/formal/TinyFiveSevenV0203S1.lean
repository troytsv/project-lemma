import TinyFiveSevenV0203Data
namespace Interval.Rotor.Seven.V0203
open Verify
set_option maxHeartbeats 0
set_option maxRecDepth 500000
theorem ok15 : node model 2 3 B02 B02 R J 15 := by unfold node; decide +kernel
theorem ok16 : node model 2 3 B02 B02 R J 16 := by unfold node; decide +kernel
theorem ok17 : node model 2 3 B02 B02 R J 17 := by unfold node; decide +kernel
theorem ok18 : node model 2 3 B02 B02 R J 18 := by unfold node; decide +kernel
theorem ok19 : node model 2 3 B02 B02 R J 19 := by unfold node; decide +kernel
theorem ok20 : node model 2 3 B02 B02 R J 20 := by unfold node; decide +kernel
theorem ok21 : node model 2 3 B02 B02 R J 21 := by unfold node; decide +kernel
theorem ok22 : node model 2 3 B02 B02 R J 22 := by unfold node; decide +kernel
theorem ok23 : node model 2 3 B02 B02 R J 23 := by unfold node; decide +kernel
theorem ok24 : node model 2 3 B02 B02 R J 24 := by unfold node; decide +kernel
end Interval.Rotor.Seven.V0203
