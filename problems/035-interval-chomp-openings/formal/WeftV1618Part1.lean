import WeftV1618Data
namespace Interval.Rotor.Weft.V1618
open Verify
set_option maxHeartbeats 0
set_option maxRecDepth 500000
theorem o0 : test 16 18 B16 B16 R J 0 := by
  unfold test entry; decide +kernel
theorem o1 : test 16 18 B16 B16 R J 1 := by
  unfold test entry; decide +kernel
theorem o2 : test 16 18 B16 B16 R J 2 := by
  unfold test entry; decide +kernel
theorem o3 : test 16 18 B16 B16 R J 3 := by
  unfold test entry; decide +kernel
theorem o4 : test 16 18 B16 B16 R J 4 := by
  unfold test entry; decide +kernel
theorem o5 : test 16 18 B16 B16 R J 5 := by
  unfold test entry; decide +kernel
theorem o6 : test 16 18 B16 B16 R J 6 := by
  unfold test entry; decide +kernel
theorem o7 : test 16 18 B16 B16 R J 7 := by
  unfold test entry; decide +kernel
theorem o8 : test 16 18 B16 B16 R J 8 := by
  unfold test entry; decide +kernel
theorem o9 : test 16 18 B16 B16 R J 9 := by
  unfold test entry; decide +kernel
theorem o10 : test 16 18 B16 B16 R J 10 := by
  unfold test entry; decide +kernel
end Interval.Rotor.Weft.V1618
