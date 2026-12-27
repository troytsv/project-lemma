import TinySixEvenDataV0201
set_option maxRecDepth 500000
set_option maxHeartbeats 0
namespace Interval.Rotor.SixEven
open Verify
namespace V0201
theorem ok27 : node model 2 1 B02 B01 R J 27 := by unfold node; decide +kernel
theorem ok28 : node model 2 1 B02 B01 R J 28 := by unfold node; decide +kernel
theorem ok29 : node model 2 1 B02 B01 R J 29 := by unfold node; decide +kernel
theorem ok30 : node model 2 1 B02 B01 R J 30 := by unfold node; decide +kernel
theorem ok31 : node model 2 1 B02 B01 R J 31 := by unfold node; decide +kernel
theorem ok32 : node model 2 1 B02 B01 R J 32 := by unfold node; decide +kernel
end V0201
end Interval.Rotor.SixEven
