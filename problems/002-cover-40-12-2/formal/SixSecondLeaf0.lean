import SixSecondData
namespace CoverForty.SixSecond
open SixPacking SmallCore BranchPrice
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem leaf0 : ¬ State codes 8 (terminal 0) [] :=
  boundary_refuted codes (by decide) (by decide) (by decide +kernel)
    (witness 0) (by decide +kernel)
theorem leaf1 : ¬ State codes 8 (terminal 1) [] :=
  boundary_refuted codes (by decide) (by decide) (by decide +kernel)
    (witness 1) (by decide +kernel)
theorem leaf2 : ¬ State codes 8 (terminal 2) [] :=
  boundary_refuted codes (by decide) (by decide) (by decide +kernel)
    (witness 2) (by decide +kernel)
theorem leaf3 : ¬ State codes 8 (terminal 3) [] :=
  boundary_refuted codes (by decide) (by decide) (by decide +kernel)
    (witness 3) (by decide +kernel)
end CoverForty.SixSecond
