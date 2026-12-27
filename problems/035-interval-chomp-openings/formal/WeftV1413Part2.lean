import WeftV1413Data
namespace Interval.Rotor.Weft.V1413
open Verify
set_option maxHeartbeats 0
set_option maxRecDepth 500000
theorem o7 : test 14 13 B14 B13 R J 7 := by
  unfold test entry; decide +kernel
theorem o8 : test 14 13 B14 B13 R J 8 := by
  unfold test entry; decide +kernel
theorem o9 : test 14 13 B14 B13 R J 9 := by
  unfold test entry; decide +kernel
theorem o10 : test 14 13 B14 B13 R J 10 := by
  unfold test entry; decide +kernel
theorem o11 : test 14 13 B14 B13 R J 11 := by
  unfold test entry; decide +kernel
end Interval.Rotor.Weft.V1413
