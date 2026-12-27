import TinySixEvenDataV0203
set_option maxRecDepth 500000
set_option maxHeartbeats 0
namespace Interval.Rotor.SixEven
open Verify
namespace V0203
theorem ok18 : node model 2 3 B02 B02 R J 18 := by unfold node; decide +kernel
theorem ok19 : node model 2 3 B02 B02 R J 19 := by unfold node; decide +kernel
theorem ok20 : node model 2 3 B02 B02 R J 20 := by unfold node; decide +kernel
theorem ok21 : node model 2 3 B02 B02 R J 21 := by unfold node; decide +kernel
theorem ok22 : node model 2 3 B02 B02 R J 22 := by unfold node; decide +kernel
theorem ok23 : node model 2 3 B02 B02 R J 23 := by unfold node; decide +kernel
theorem ok24 : node model 2 3 B02 B02 R J 24 := by unfold node; decide +kernel
theorem ok25 : node model 2 3 B02 B02 R J 25 := by unfold node; decide +kernel
theorem ok26 : node model 2 3 B02 B02 R J 26 := by unfold node; decide +kernel
theorem ok27 : node model 2 3 B02 B02 R J 27 := by unfold node; decide +kernel
end V0203
end Interval.Rotor.SixEven
