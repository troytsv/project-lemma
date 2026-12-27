import TinyNineV0404Data
open Interval.Rotor (Form Fits Matrix norm)
namespace Interval.Crank.Nine.V0404
open Interval.Rotor.Verify (Space Hop every subcheck base upto)
open Interval.Crank.Verify
set_option maxHeartbeats 0
set_option maxRecDepth 500000
private def maTest9 := maincheck model 4 4 9 (B04 9) (B04 9) (R (norm model 9)) (R (norm model 10)) (J 9)
private theorem ma9At0 : every (fun i => maTest9 (0+i)) 320 = true := by decide +kernel
private theorem ma9At320 : every (fun i => maTest9 (320+i)) 320 = true := by decide +kernel
private theorem ma9At640 : every (fun i => maTest9 (640+i)) 320 = true := by decide +kernel
private theorem ma9At960 : every (fun i => maTest9 (960+i)) 320 = true := by decide +kernel
private theorem ma9At1280 : every (fun i => maTest9 (1280+i)) 320 = true := by decide +kernel
private theorem ma9At1600 : every (fun i => maTest9 (1600+i)) 320 = true := by decide +kernel
private theorem ma9At1920 : every (fun i => maTest9 (1920+i)) 173 = true := by decide +kernel
private def suTest9 := subcheck model 4 4 9 (B04 9) (B04 9) (R (norm model 9)) (R (norm model 10)) (J 9)
private theorem su9At0 : every (fun i => suTest9 (0+i)) 500 = true := by decide +kernel
private theorem su9At500 : every (fun i => suTest9 (500+i)) 500 = true := by decide +kernel
private theorem su9At1000 : every (fun i => suTest9 (1000+i)) 500 = true := by decide +kernel
private theorem su9At1500 : every (fun i => suTest9 (1500+i)) 500 = true := by decide +kernel
private theorem su9At2000 : every (fun i => suTest9 (2000+i)) 500 = true := by decide +kernel
private theorem su9At2500 : every (fun i => suTest9 (2500+i)) 500 = true := by decide +kernel
private theorem su9At3000 : every (fun i => suTest9 (3000+i)) 13 = true := by decide +kernel
theorem ok9 : node model 4 4 B04 B04 R J 9 := by
  unfold node gate
  apply (Bool.and_eq_true _ _).mpr
  refine ⟨(Bool.and_eq_true _ _).mpr ⟨?_, (@stitch suTest9 3000 13 (@stitch suTest9 2500 500 (@stitch suTest9 2000 500 (@stitch suTest9 1500 500 (@stitch suTest9 1000 500 (@stitch suTest9 500 500 (@stitch suTest9 0 500 (show every suTest9 0 = true from rfl) su9At0) su9At500) su9At1000) su9At1500) su9At2000) su9At2500) su9At3000)⟩,(@stitch maTest9 1920 173 (@stitch maTest9 1600 320 (@stitch maTest9 1280 320 (@stitch maTest9 960 320 (@stitch maTest9 640 320 (@stitch maTest9 320 320 (@stitch maTest9 0 320 (show every maTest9 0 = true from rfl) ma9At0) ma9At320) ma9At640) ma9At960) ma9At1280) ma9At1600) ma9At1920)⟩
  decide +kernel
end Interval.Crank.Nine.V0404
