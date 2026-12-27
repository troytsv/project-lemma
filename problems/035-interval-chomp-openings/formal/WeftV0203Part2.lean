import WeftV0203Data
namespace Interval.Rotor.Weft.V0203
open Verify
set_option maxHeartbeats 0
set_option maxRecDepth 500000
theorem o12 : test 2 3 B02 B02 R J 12 := by
  unfold test entry; decide +kernel
theorem o13 : test 2 3 B02 B02 R J 13 := by
  unfold test entry; decide +kernel
theorem o14 : test 2 3 B02 B02 R J 14 := by
  unfold test entry; decide +kernel
theorem o15 : test 2 3 B02 B02 R J 15 := by
  unfold test entry; decide +kernel
theorem o16 : test 2 3 B02 B02 R J 16 := by
  unfold test entry; decide +kernel
theorem o17 : test 2 3 B02 B02 R J 17 := by
  unfold test entry; decide +kernel
end Interval.Rotor.Weft.V0203
