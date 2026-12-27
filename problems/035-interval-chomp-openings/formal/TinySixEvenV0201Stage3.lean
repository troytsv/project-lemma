import TinySixEvenDataV0201
set_option maxRecDepth 500000
set_option maxHeartbeats 0
namespace Interval.Rotor.SixEven
open Verify
namespace V0201
theorem ok21 : node model 2 1 B02 B01 R J 21 := by unfold node; decide +kernel
theorem ok22 : node model 2 1 B02 B01 R J 22 := by unfold node; decide +kernel
theorem ok23 : node model 2 1 B02 B01 R J 23 := by unfold node; decide +kernel
theorem ok24 : node model 2 1 B02 B01 R J 24 := by unfold node; decide +kernel
theorem ok25 : node model 2 1 B02 B01 R J 25 := by unfold node; decide +kernel
theorem ok26 : node model 2 1 B02 B01 R J 26 := by unfold node; decide +kernel
end V0201
end Interval.Rotor.SixEven
