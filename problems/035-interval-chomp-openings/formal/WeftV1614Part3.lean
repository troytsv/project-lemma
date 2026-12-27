import WeftV1614Data
namespace Interval.Rotor.Weft.V1614
open Verify
set_option maxHeartbeats 0
set_option maxRecDepth 500000
theorem o13 : test 16 14 B16 B14 R J 13 := by
  unfold test entry; decide +kernel
theorem o14 : test 16 14 B16 B14 R J 14 := by
  unfold test entry; decide +kernel
theorem o15 : test 16 14 B16 B14 R J 15 := by
  unfold test entry; decide +kernel
theorem o16 : test 16 14 B16 B14 R J 16 := by
  unfold test entry; decide +kernel
theorem o17 : test 16 14 B16 B14 R J 17 := by
  unfold test entry; decide +kernel
theorem o18 : test 16 14 B16 B14 R J 18 := by
  unfold test entry; decide +kernel
end Interval.Rotor.Weft.V1614
