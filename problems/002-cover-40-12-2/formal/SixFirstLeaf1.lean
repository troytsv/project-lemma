import SixFirstData
namespace CoverForty.SixFirst
open SixPacking SmallCore BranchPrice
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem leaf4 : ¬ State codes 8 (terminal 4) [] :=
  boundary_refuted codes (by decide) (by decide) (by decide +kernel)
    (witness 4) (by decide +kernel)
theorem leaf5 : ¬ State codes 8 (terminal 5) [] :=
  boundary_refuted codes (by decide) (by decide) (by decide +kernel)
    (witness 5) (by decide +kernel)
theorem leaf6 : ¬ State codes 8 (terminal 6) [] :=
  boundary_refuted codes (by decide) (by decide) (by decide +kernel)
    (witness 6) (by decide +kernel)
theorem leaf7 : ¬ State codes 8 (terminal 7) [] :=
  boundary_refuted codes (by decide) (by decide) (by decide +kernel)
    (witness 7) (by decide +kernel)
end CoverForty.SixFirst
