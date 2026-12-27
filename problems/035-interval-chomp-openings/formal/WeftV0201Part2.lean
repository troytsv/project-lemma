import WeftV0201Data
namespace Interval.Rotor.Weft.V0201
open Verify
set_option maxHeartbeats 0
set_option maxRecDepth 500000
theorem o9 : test 2 1 B02 B01 R J 9 := by
  unfold test entry; decide +kernel
theorem o10 : test 2 1 B02 B01 R J 10 := by
  unfold test entry; decide +kernel
theorem o11 : test 2 1 B02 B01 R J 11 := by
  unfold test entry; decide +kernel
theorem o12 : test 2 1 B02 B01 R J 12 := by
  unfold test entry; decide +kernel
theorem o13 : test 2 1 B02 B01 R J 13 := by
  unfold test entry; decide +kernel
end Interval.Rotor.Weft.V0201
