import TinySixEvenDataV0202
set_option maxRecDepth 500000
set_option maxHeartbeats 0
namespace Interval.Rotor.SixEven
open Verify
namespace V0202
theorem ok31 : node model 2 2 B02 B02 R J 31 := by unfold node; decide +kernel
theorem ok32 : node model 2 2 B02 B02 R J 32 := by unfold node; decide +kernel
theorem ok33 : node model 2 2 B02 B02 R J 33 := by unfold node; decide +kernel
theorem ok34 : node model 2 2 B02 B02 R J 34 := by unfold node; decide +kernel
theorem ok35 : node model 2 2 B02 B02 R J 35 := by unfold node; decide +kernel
theorem ok36 : node model 2 2 B02 B02 R J 36 := by unfold node; decide +kernel
theorem ok37 : node model 2 2 B02 B02 R J 37 := by unfold node; decide +kernel
end V0202
end Interval.Rotor.SixEven
