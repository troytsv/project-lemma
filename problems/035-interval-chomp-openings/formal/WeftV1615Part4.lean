import WeftV1615Data
namespace Interval.Rotor.Weft.V1615
open Verify
set_option maxHeartbeats 0
set_option maxRecDepth 500000
theorem o15 : test 16 15 B16 B15 R J 15 := by
  unfold test entry; decide +kernel
theorem o16 : test 16 15 B16 B15 R J 16 := by
  unfold test entry; decide +kernel
theorem o17 : test 16 15 B16 B15 R J 17 := by
  unfold test entry; decide +kernel
theorem o18 : test 16 15 B16 B15 R J 18 := by
  unfold test entry; decide +kernel
theorem o19 : test 16 15 B16 B15 R J 19 := by
  unfold test entry; decide +kernel
theorem o20 : test 16 15 B16 B15 R J 20 := by
  unfold test entry; decide +kernel
end Interval.Rotor.Weft.V1615
