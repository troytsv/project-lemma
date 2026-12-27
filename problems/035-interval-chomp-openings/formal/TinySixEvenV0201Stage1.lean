import TinySixEvenDataV0201
set_option maxRecDepth 500000
set_option maxHeartbeats 0
namespace Interval.Rotor.SixEven
open Verify
namespace V0201
theorem ok0 : node model 2 1 B02 B01 R J 0 := by unfold node; decide +kernel
theorem ok1 : node model 2 1 B02 B01 R J 1 := by unfold node; decide +kernel
theorem ok2 : node model 2 1 B02 B01 R J 2 := by unfold node; decide +kernel
theorem ok3 : node model 2 1 B02 B01 R J 3 := by unfold node; decide +kernel
theorem ok4 : node model 2 1 B02 B01 R J 4 := by unfold node; decide +kernel
theorem ok5 : node model 2 1 B02 B01 R J 5 := by unfold node; decide +kernel
theorem ok6 : node model 2 1 B02 B01 R J 6 := by unfold node; decide +kernel
theorem ok7 : node model 2 1 B02 B01 R J 7 := by unfold node; decide +kernel
theorem ok8 : node model 2 1 B02 B01 R J 8 := by unfold node; decide +kernel
theorem ok9 : node model 2 1 B02 B01 R J 9 := by unfold node; decide +kernel
theorem ok10 : node model 2 1 B02 B01 R J 10 := by unfold node; decide +kernel
theorem ok11 : node model 2 1 B02 B01 R J 11 := by unfold node; decide +kernel
theorem ok12 : node model 2 1 B02 B01 R J 12 := by unfold node; decide +kernel
theorem ok13 : node model 2 1 B02 B01 R J 13 := by unfold node; decide +kernel
theorem ok14 : node model 2 1 B02 B01 R J 14 := by unfold node; decide +kernel
end V0201
end Interval.Rotor.SixEven
