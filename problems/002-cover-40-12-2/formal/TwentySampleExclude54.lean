import TwentySampleColorPilot54Data
import TwentySampleHints54Data
import TwentySampleHintTransfer

namespace CoverForty.TwentySample
open SmallCore BranchPrice ColorTree ColorTree.Pilot

set_option maxHeartbeats 5000000
set_option maxRecDepth 100000

private theorem root_check : hintCheck rejectAt need54 base54 pool54 tree54 hints54 = true := by
  decide +kernel

theorem exclude_54 {M : Prefix} (model : SampleModel 4 firstFour M) : maskRow 54 ∉ M.toFinset := by
  apply no_root_of_empty (by decide) (by decide +kernel) pool54 _ (empty_of_hints root_check) model
  decide +kernel

#print axioms exclude_54
end CoverForty.TwentySample
