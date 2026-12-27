import TinyNineV0302Data
open Interval.Rotor (Form Fits Matrix norm)
namespace Interval.Crank.Nine.V0302
open Interval.Rotor.Verify (Space Hop every subcheck base upto)
open Interval.Crank.Verify
set_option maxHeartbeats 0
set_option maxRecDepth 500000
theorem ok0 : node model 3 2 B03 B02 R J 0 := by unfold node; decide +kernel
theorem ok1 : node model 3 2 B03 B02 R J 1 := by unfold node; decide +kernel
theorem ok2 : node model 3 2 B03 B02 R J 2 := by unfold node; decide +kernel
theorem ok3 : node model 3 2 B03 B02 R J 3 := by unfold node; decide +kernel
theorem ok4 : node model 3 2 B03 B02 R J 4 := by unfold node; decide +kernel
theorem ok5 : node model 3 2 B03 B02 R J 5 := by unfold node; decide +kernel
theorem ok6 : node model 3 2 B03 B02 R J 6 := by unfold node; decide +kernel
theorem ok7 : node model 3 2 B03 B02 R J 7 := by unfold node; decide +kernel
theorem ok8 : node model 3 2 B03 B02 R J 8 := by unfold node; decide +kernel
private def maTest9 := maincheck model 3 2 9 (B03 9) (B02 9) (R (norm model 9)) (R (norm model 10)) (J 9)
private theorem ma9At0 : every (fun i => maTest9 (0+i)) 320 = true := by decide +kernel
private theorem ma9At320 : every (fun i => maTest9 (320+i)) 320 = true := by decide +kernel
private theorem ma9At640 : every (fun i => maTest9 (640+i)) 320 = true := by decide +kernel
private theorem ma9At960 : every (fun i => maTest9 (960+i)) 320 = true := by decide +kernel
private theorem ma9At1280 : every (fun i => maTest9 (1280+i)) 320 = true := by decide +kernel
private theorem ma9At1600 : every (fun i => maTest9 (1600+i)) 114 = true := by decide +kernel
private def suTest9 := subcheck model 3 2 9 (B03 9) (B02 9) (R (norm model 9)) (R (norm model 10)) (J 9)
private theorem su9At0 : every (fun i => suTest9 (0+i)) 401 = true := by decide +kernel
theorem ok9 : node model 3 2 B03 B02 R J 9 := by
  unfold node gate
  apply (Bool.and_eq_true _ _).mpr
  refine ⟨(Bool.and_eq_true _ _).mpr ⟨?_, (@stitch suTest9 0 401 (show every suTest9 0 = true from rfl) su9At0)⟩,(@stitch maTest9 1600 114 (@stitch maTest9 1280 320 (@stitch maTest9 960 320 (@stitch maTest9 640 320 (@stitch maTest9 320 320 (@stitch maTest9 0 320 (show every maTest9 0 = true from rfl) ma9At0) ma9At320) ma9At640) ma9At960) ma9At1280) ma9At1600)⟩
  decide +kernel
end Interval.Crank.Nine.V0302
