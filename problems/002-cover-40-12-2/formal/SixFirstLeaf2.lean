import SixFirstData
namespace CoverForty.SixFirst
open SixPacking SmallCore BranchPrice
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem leaf8 : ¬ State codes 8 (terminal 8) [] :=
  boundary_refuted codes (by decide) (by decide) (by decide +kernel)
    (witness 8) (by decide +kernel)
theorem leaf9 : ¬ State codes 8 (terminal 9) [] :=
  boundary_refuted codes (by decide) (by decide) (by decide +kernel)
    (witness 9) (by decide +kernel)
theorem leaf10 : ¬ State codes 8 (terminal 10) [] :=
  boundary_refuted codes (by decide) (by decide) (by decide +kernel)
    (witness 10) (by decide +kernel)
theorem leaf11 : ¬ State codes 8 (terminal 11) [] :=
  boundary_refuted codes (by decide) (by decide) (by decide +kernel)
    (witness 11) (by decide +kernel)
end CoverForty.SixFirst
