import WeftV0203Data
namespace Interval.Rotor.Weft.V0203
open Verify
set_option maxHeartbeats 0
set_option maxRecDepth 500000
theorem o28 : test 2 3 B02 B02 R J 28 := by
  unfold test entry; decide +kernel
theorem o29 : test 2 3 B02 B02 R J 29 := by
  unfold test entry; decide +kernel
theorem o30 : test 2 3 B02 B02 R J 30 := by
  unfold test entry; decide +kernel
theorem o31 : test 2 3 B02 B02 R J 31 := by
  unfold test entry; decide +kernel
theorem o32 : test 2 3 B02 B02 R J 32 := by
  unfold test entry; decide +kernel
end Interval.Rotor.Weft.V0203
