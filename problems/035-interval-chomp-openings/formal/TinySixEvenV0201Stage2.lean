import TinySixEvenDataV0201
set_option maxRecDepth 500000
set_option maxHeartbeats 0
namespace Interval.Rotor.SixEven
open Verify
namespace V0201
theorem ok15 : node model 2 1 B02 B01 R J 15 := by unfold node; decide +kernel
theorem ok16 : node model 2 1 B02 B01 R J 16 := by unfold node; decide +kernel
theorem ok17 : node model 2 1 B02 B01 R J 17 := by unfold node; decide +kernel
theorem ok18 : node model 2 1 B02 B01 R J 18 := by unfold node; decide +kernel
theorem ok19 : node model 2 1 B02 B01 R J 19 := by unfold node; decide +kernel
theorem ok20 : node model 2 1 B02 B01 R J 20 := by unfold node; decide +kernel
end V0201
end Interval.Rotor.SixEven
