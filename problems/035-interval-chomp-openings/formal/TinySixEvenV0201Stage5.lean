import TinySixEvenDataV0201
set_option maxRecDepth 500000
set_option maxHeartbeats 0
namespace Interval.Rotor.SixEven
open Verify
namespace V0201
theorem ok33 : node model 2 1 B02 B01 R J 33 := by unfold node; decide +kernel
theorem ok34 : node model 2 1 B02 B01 R J 34 := by unfold node; decide +kernel
theorem ok35 : node model 2 1 B02 B01 R J 35 := by unfold node; decide +kernel
theorem ok36 : node model 2 1 B02 B01 R J 36 := by unfold node; decide +kernel
theorem ok37 : node model 2 1 B02 B01 R J 37 := by unfold node; decide +kernel
theorem ok38 : node model 2 1 B02 B01 R J 38 := by unfold node; decide +kernel
end V0201
end Interval.Rotor.SixEven
