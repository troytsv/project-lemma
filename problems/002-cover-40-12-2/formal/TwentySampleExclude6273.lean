import TwentySampleColorPilotData
import TwentySampleColorTransfer

namespace CoverForty.TwentySample
open SmallCore BranchPrice ColorTree ColorTree.Pilot

set_option maxHeartbeats 5000000
set_option maxRecDepth 100000

private theorem root_check : check rowTest need6273 base6273 pool6273 tree6273 = true := by decide +kernel

theorem exclude_6273 {M : Prefix} (model : SampleModel 4 firstFour M) : maskRow 6273 ∉ M.toFinset := by
  apply no_root_of_tree (by decide) (by decide +kernel) pool6273 tree6273 _ root_check model
  decide +kernel

#print axioms exclude_6273
end CoverForty.TwentySample
