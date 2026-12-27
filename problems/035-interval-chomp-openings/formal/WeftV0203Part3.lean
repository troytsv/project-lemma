import WeftV0203Data
namespace Interval.Rotor.Weft.V0203
open Verify
set_option maxHeartbeats 0
set_option maxRecDepth 500000
theorem o18 : test 2 3 B02 B02 R J 18 := by
  unfold test entry; decide +kernel
theorem o19 : test 2 3 B02 B02 R J 19 := by
  unfold test entry; decide +kernel
theorem o20 : test 2 3 B02 B02 R J 20 := by
  unfold test entry; decide +kernel
theorem o21 : test 2 3 B02 B02 R J 21 := by
  unfold test entry; decide +kernel
theorem o22 : test 2 3 B02 B02 R J 22 := by
  unfold test entry; decide +kernel
end Interval.Rotor.Weft.V0203
