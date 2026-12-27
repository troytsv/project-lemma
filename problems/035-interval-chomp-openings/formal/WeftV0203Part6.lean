import WeftV0203Data
namespace Interval.Rotor.Weft.V0203
open Verify
set_option maxHeartbeats 0
set_option maxRecDepth 500000
theorem o33 : test 2 3 B02 B02 R J 33 := by
  unfold test entry; decide +kernel
theorem o34 : test 2 3 B02 B02 R J 34 := by
  unfold test entry; decide +kernel
theorem o35 : test 2 3 B02 B02 R J 35 := by
  unfold test entry; decide +kernel
theorem o36 : test 2 3 B02 B02 R J 36 := by
  unfold test entry; decide +kernel
theorem o37 : test 2 3 B02 B02 R J 37 := by
  unfold test entry; decide +kernel
end Interval.Rotor.Weft.V0203
