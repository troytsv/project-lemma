import WeftV1614Data
namespace Interval.Rotor.Weft.V1614
open Verify
set_option maxHeartbeats 0
set_option maxRecDepth 500000
theorem o0 : test 16 14 B16 B14 R J 0 := by
  unfold test entry; decide +kernel
theorem o1 : test 16 14 B16 B14 R J 1 := by
  unfold test entry; decide +kernel
theorem o2 : test 16 14 B16 B14 R J 2 := by
  unfold test entry; decide +kernel
theorem o3 : test 16 14 B16 B14 R J 3 := by
  unfold test entry; decide +kernel
theorem o4 : test 16 14 B16 B14 R J 4 := by
  unfold test entry; decide +kernel
theorem o5 : test 16 14 B16 B14 R J 5 := by
  unfold test entry; decide +kernel
theorem o6 : test 16 14 B16 B14 R J 6 := by
  unfold test entry; decide +kernel
theorem o7 : test 16 14 B16 B14 R J 7 := by
  unfold test entry; decide +kernel
end Interval.Rotor.Weft.V1614
