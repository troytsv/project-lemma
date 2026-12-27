import TinySixEvenDataV0202
set_option maxRecDepth 500000
set_option maxHeartbeats 0
namespace Interval.Rotor.SixEven
open Verify
namespace V0202
theorem ok38 : node model 2 2 B02 B02 R J 38 := by unfold node; decide +kernel
theorem ok39 : node model 2 2 B02 B02 R J 39 := by unfold node; decide +kernel
theorem ok40 : node model 2 2 B02 B02 R J 40 := by unfold node; decide +kernel
theorem ok41 : node model 2 2 B02 B02 R J 41 := by unfold node; decide +kernel
theorem ok42 : node model 2 2 B02 B02 R J 42 := by unfold node; decide +kernel
theorem ok43 : node model 2 2 B02 B02 R J 43 := by unfold node; decide +kernel
theorem ok44 : node model 2 2 B02 B02 R J 44 := by unfold node; decide +kernel
end V0202
end Interval.Rotor.SixEven
