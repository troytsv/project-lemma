import WeftV1315Data
namespace Interval.Rotor.Weft.V1315
open Verify
set_option maxHeartbeats 0
set_option maxRecDepth 500000
theorem o12 : test 13 15 B13 B13 R J 12 := by
  unfold test entry; decide +kernel
theorem o13 : test 13 15 B13 B13 R J 13 := by
  unfold test entry; decide +kernel
theorem o14 : test 13 15 B13 B13 R J 14 := by
  unfold test entry; decide +kernel
theorem o15 : test 13 15 B13 B13 R J 15 := by
  unfold test entry; decide +kernel
theorem o16 : test 13 15 B13 B13 R J 16 := by
  unfold test entry; decide +kernel
theorem o17 : test 13 15 B13 B13 R J 17 := by
  unfold test entry; decide +kernel
end Interval.Rotor.Weft.V1315
