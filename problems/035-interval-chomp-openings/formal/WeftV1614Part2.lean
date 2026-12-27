import WeftV1614Data
namespace Interval.Rotor.Weft.V1614
open Verify
set_option maxHeartbeats 0
set_option maxRecDepth 500000
theorem o8 : test 16 14 B16 B14 R J 8 := by
  unfold test entry; decide +kernel
theorem o9 : test 16 14 B16 B14 R J 9 := by
  unfold test entry; decide +kernel
theorem o10 : test 16 14 B16 B14 R J 10 := by
  unfold test entry; decide +kernel
theorem o11 : test 16 14 B16 B14 R J 11 := by
  unfold test entry; decide +kernel
theorem o12 : test 16 14 B16 B14 R J 12 := by
  unfold test entry; decide +kernel
end Interval.Rotor.Weft.V1614
