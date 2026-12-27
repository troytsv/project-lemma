import WeftV1413Data
namespace Interval.Rotor.Weft.V1413
open Verify
set_option maxHeartbeats 0
set_option maxRecDepth 500000
theorem o0 : test 14 13 B14 B13 R J 0 := by
  unfold test entry; decide +kernel
theorem o1 : test 14 13 B14 B13 R J 1 := by
  unfold test entry; decide +kernel
theorem o2 : test 14 13 B14 B13 R J 2 := by
  unfold test entry; decide +kernel
theorem o3 : test 14 13 B14 B13 R J 3 := by
  unfold test entry; decide +kernel
theorem o4 : test 14 13 B14 B13 R J 4 := by
  unfold test entry; decide +kernel
theorem o5 : test 14 13 B14 B13 R J 5 := by
  unfold test entry; decide +kernel
theorem o6 : test 14 13 B14 B13 R J 6 := by
  unfold test entry; decide +kernel
end Interval.Rotor.Weft.V1413
