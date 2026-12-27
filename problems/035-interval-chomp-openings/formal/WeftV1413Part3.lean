import WeftV1413Data
namespace Interval.Rotor.Weft.V1413
open Verify
set_option maxHeartbeats 0
set_option maxRecDepth 500000
theorem o12 : test 14 13 B14 B13 R J 12 := by
  unfold test entry; decide +kernel
theorem o13 : test 14 13 B14 B13 R J 13 := by
  unfold test entry; decide +kernel
theorem o14 : test 14 13 B14 B13 R J 14 := by
  unfold test entry; decide +kernel
theorem o15 : test 14 13 B14 B13 R J 15 := by
  unfold test entry; decide +kernel
theorem o16 : test 14 13 B14 B13 R J 16 := by
  unfold test entry; decide +kernel
end Interval.Rotor.Weft.V1413
