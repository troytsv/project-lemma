import TinySixEvenDataV1312
import TinySixEvenPeak
set_option maxRecDepth 500000
set_option maxHeartbeats 0
namespace Interval.Rotor.SixEven
open Verify
namespace V1312
theorem ok34 : node model 13 12 B13 B12 R J 34 := by unfold node; decide +kernel
theorem ok35 : node model 13 12 B13 B12 R J 35 := by unfold node; decide +kernel
theorem ok36 : node model 13 12 B13 B12 R J 36 := V1312Sample.peak
theorem ok37 : node model 13 12 B13 B12 R J 37 := by unfold node; decide +kernel
end V1312
end Interval.Rotor.SixEven
