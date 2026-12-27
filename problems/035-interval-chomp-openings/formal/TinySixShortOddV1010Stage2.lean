import TinySixShortOddDataV1010
import TinySixShortOddV1010Stage1
set_option maxRecDepth 500000
set_option maxHeartbeats 0
namespace Interval.Rotor.SixShortOdd
open Verify
namespace V1010
theorem ok11 : node model 10 10 B10 B10 R J 11 := by unfold node; decide +kernel
theorem ok12 : node model 10 10 B10 B10 R J 12 := by unfold node; decide +kernel
theorem ok13 : node model 10 10 B10 B10 R J 13 := by unfold node; decide +kernel
theorem ok14 : node model 10 10 B10 B10 R J 14 := by unfold node; decide +kernel
theorem ok15 : node model 10 10 B10 B10 R J 15 := by unfold node; decide +kernel
theorem ok16 : node model 10 10 B10 B10 R J 16 := by unfold node; decide +kernel
theorem done : Done model 10 10 B10 B10 4 5 := by
  refine ⟨R,J,?_,(@upto 16 (node model 10 10 B10 B10 R J) (@upto 15 (node model 10 10 B10 B10 R J) (@upto 14 (node model 10 10 B10 B10 R J) (@upto 13 (node model 10 10 B10 B10 R J) (@upto 12 (node model 10 10 B10 B10 R J) (@upto 11 (node model 10 10 B10 B10 R J) (@upto 10 (node model 10 10 B10 B10 R J) (@upto 9 (node model 10 10 B10 B10 R J) (@upto 8 (node model 10 10 B10 B10 R J) (@upto 7 (node model 10 10 B10 B10 R J) (@upto 6 (node model 10 10 B10 B10 R J) (@upto 5 (node model 10 10 B10 B10 R J) (@upto 4 (node model 10 10 B10 B10 R J) (@upto 3 (node model 10 10 B10 B10 R J) (@upto 2 (node model 10 10 B10 B10 R J) (@upto 1 (node model 10 10 B10 B10 R J) (@upto 0 (node model 10 10 B10 B10 R J) (@base (node model 10 10 B10 B10 R J)) ok0) ok1) ok2) ok3) ok4) ok5) ok6) ok7) ok8) ok9) ok10) ok11) ok12) ok13) ok14) ok15) ok16)⟩
  decide +kernel
#print axioms done
end V1010
end Interval.Rotor.SixShortOdd
