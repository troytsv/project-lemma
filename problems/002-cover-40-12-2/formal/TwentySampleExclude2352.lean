import TwentySampleColorPilot2352Data
import TwentySampleHints2352Data
import TwentySampleHintTransfer

namespace CoverForty.TwentySample
open SmallCore BranchPrice ColorTree ColorTree.Pilot

set_option maxHeartbeats 30000000
set_option maxRecDepth 100000

private theorem root_check : hintCheck rejectAt need2352 base2352 pool2352 tree2352 hints2352 = true := by
  decide +kernel

theorem exclude_2352 {M : Prefix} (model : SampleModel 4 firstFour M) : maskRow 2352 ∉ M.toFinset := by
  apply no_root_of_empty (by decide) (by decide +kernel) pool2352 _ (empty_of_hints root_check) model
  decide +kernel

#print axioms exclude_2352
end CoverForty.TwentySample
