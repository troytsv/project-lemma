import SixFirstData
namespace CoverForty.SixFirst
open SixPacking SmallCore BranchPrice
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem leaf12 : ¬ State codes 8 (terminal 12) [] :=
  boundary_refuted codes (by decide) (by decide) (by decide +kernel)
    (witness 12) (by decide +kernel)
theorem leaf13 : ¬ State codes 8 (terminal 13) [] :=
  boundary_refuted codes (by decide) (by decide) (by decide +kernel)
    (witness 13) (by decide +kernel)
theorem leaf14 : ¬ State codes 8 (terminal 14) [] :=
  boundary_refuted codes (by decide) (by decide) (by decide +kernel)
    (witness 14) (by decide +kernel)
end CoverForty.SixFirst
