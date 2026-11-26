import TwentySampleColorPilot2092Data
import TwentySampleHints2092Data
import TwentySampleHintTransfer

namespace CoverForty.TwentySample
open SmallCore BranchPrice ColorTree ColorTree.Pilot

set_option maxHeartbeats 30000000
set_option maxRecDepth 100000

private theorem root_check : hintCheck rejectAt need2092 base2092 pool2092 tree2092 hints2092 = true := by
  decide +kernel

theorem exclude_2092 {M : Prefix} (model : SampleModel 4 firstFour M) : maskRow 2092 ∉ M.toFinset := by
  apply no_root_of_empty (by decide) (by decide +kernel) pool2092 _ (empty_of_hints root_check) model
  decide +kernel

#print axioms exclude_2092
end CoverForty.TwentySample
