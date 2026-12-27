import TinyNineV0404Data
open Interval.Rotor (Form Fits Matrix norm)
namespace Interval.Crank.Nine.V0404
open Interval.Rotor.Verify (Space Hop every subcheck base upto)
open Interval.Crank.Verify
set_option maxHeartbeats 0
set_option maxRecDepth 500000
theorem ok0 : node model 4 4 B04 B04 R J 0 := by unfold node; decide +kernel
theorem ok1 : node model 4 4 B04 B04 R J 1 := by unfold node; decide +kernel
theorem ok2 : node model 4 4 B04 B04 R J 2 := by unfold node; decide +kernel
theorem ok3 : node model 4 4 B04 B04 R J 3 := by unfold node; decide +kernel
theorem ok4 : node model 4 4 B04 B04 R J 4 := by unfold node; decide +kernel
theorem ok5 : node model 4 4 B04 B04 R J 5 := by unfold node; decide +kernel
theorem ok6 : node model 4 4 B04 B04 R J 6 := by unfold node; decide +kernel
private def maTest7 := maincheck model 4 4 7 (B04 7) (B04 7) (R (norm model 7)) (R (norm model 8)) (J 7)
private theorem ma7At0 : every (fun i => maTest7 (0+i)) 320 = true := by decide +kernel
private theorem ma7At320 : every (fun i => maTest7 (320+i)) 320 = true := by decide +kernel
private theorem ma7At640 : every (fun i => maTest7 (640+i)) 320 = true := by decide +kernel
private theorem ma7At960 : every (fun i => maTest7 (960+i)) 134 = true := by decide +kernel
private def suTest7 := subcheck model 4 4 7 (B04 7) (B04 7) (R (norm model 7)) (R (norm model 8)) (J 7)
private theorem su7At0 : every (fun i => suTest7 (0+i)) 500 = true := by decide +kernel
private theorem su7At500 : every (fun i => suTest7 (500+i)) 500 = true := by decide +kernel
private theorem su7At1000 : every (fun i => suTest7 (1000+i)) 500 = true := by decide +kernel
private theorem su7At1500 : every (fun i => suTest7 (1500+i)) 500 = true := by decide +kernel
private theorem su7At2000 : every (fun i => suTest7 (2000+i)) 442 = true := by decide +kernel
theorem ok7 : node model 4 4 B04 B04 R J 7 := by
  unfold node gate
  apply (Bool.and_eq_true _ _).mpr
  refine ⟨(Bool.and_eq_true _ _).mpr ⟨?_, (@stitch suTest7 2000 442 (@stitch suTest7 1500 500 (@stitch suTest7 1000 500 (@stitch suTest7 500 500 (@stitch suTest7 0 500 (show every suTest7 0 = true from rfl) su7At0) su7At500) su7At1000) su7At1500) su7At2000)⟩,(@stitch maTest7 960 134 (@stitch maTest7 640 320 (@stitch maTest7 320 320 (@stitch maTest7 0 320 (show every maTest7 0 = true from rfl) ma7At0) ma7At320) ma7At640) ma7At960)⟩
  decide +kernel
end Interval.Crank.Nine.V0404
