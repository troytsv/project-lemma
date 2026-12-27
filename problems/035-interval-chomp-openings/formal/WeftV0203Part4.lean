import WeftV0203Data
namespace Interval.Rotor.Weft.V0203
open Verify
set_option maxHeartbeats 0
set_option maxRecDepth 500000
theorem o23 : test 2 3 B02 B02 R J 23 := by
  unfold test entry; decide +kernel
theorem o24 : test 2 3 B02 B02 R J 24 := by
  unfold test entry; decide +kernel
theorem o25 : test 2 3 B02 B02 R J 25 := by
  unfold test entry; decide +kernel
theorem o26 : test 2 3 B02 B02 R J 26 := by
  unfold test entry; decide +kernel
theorem o27 : test 2 3 B02 B02 R J 27 := by
  unfold test entry; decide +kernel
end Interval.Rotor.Weft.V0203
