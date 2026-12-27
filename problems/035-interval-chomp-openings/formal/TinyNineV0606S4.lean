import TinyNineV0606Data
open Interval.Rotor (Form Fits Matrix norm)
namespace Interval.Crank.Nine.V0606
open Interval.Rotor.Verify (Space Hop every subcheck base upto)
open Interval.Crank.Verify
set_option maxHeartbeats 0
set_option maxRecDepth 500000
private def maTest14 := maincheck model 6 6 14 (B06 14) (B06 14) (R (norm model 14)) (R (norm model 15)) (J 14)
private theorem ma14At0 : every (fun i => maTest14 (0+i)) 320 = true := by decide +kernel
private theorem ma14At320 : every (fun i => maTest14 (320+i)) 320 = true := by decide +kernel
private theorem ma14At640 : every (fun i => maTest14 (640+i)) 320 = true := by decide +kernel
private theorem ma14At960 : every (fun i => maTest14 (960+i)) 320 = true := by decide +kernel
private theorem ma14At1280 : every (fun i => maTest14 (1280+i)) 320 = true := by decide +kernel
private theorem ma14At1600 : every (fun i => maTest14 (1600+i)) 320 = true := by decide +kernel
private theorem ma14At1920 : every (fun i => maTest14 (1920+i)) 100 = true := by decide +kernel
private def suTest14 := subcheck model 6 6 14 (B06 14) (B06 14) (R (norm model 14)) (R (norm model 15)) (J 14)
private theorem su14At0 : every (fun i => suTest14 (0+i)) 500 = true := by decide +kernel
private theorem su14At500 : every (fun i => suTest14 (500+i)) 500 = true := by decide +kernel
private theorem su14At1000 : every (fun i => suTest14 (1000+i)) 500 = true := by decide +kernel
private theorem su14At1500 : every (fun i => suTest14 (1500+i)) 500 = true := by decide +kernel
private theorem su14At2000 : every (fun i => suTest14 (2000+i)) 138 = true := by decide +kernel
theorem ok14 : node model 6 6 B06 B06 R J 14 := by
  unfold node gate
  apply (Bool.and_eq_true _ _).mpr
  refine ⟨(Bool.and_eq_true _ _).mpr ⟨?_, (@stitch suTest14 2000 138 (@stitch suTest14 1500 500 (@stitch suTest14 1000 500 (@stitch suTest14 500 500 (@stitch suTest14 0 500 (show every suTest14 0 = true from rfl) su14At0) su14At500) su14At1000) su14At1500) su14At2000)⟩,(@stitch maTest14 1920 100 (@stitch maTest14 1600 320 (@stitch maTest14 1280 320 (@stitch maTest14 960 320 (@stitch maTest14 640 320 (@stitch maTest14 320 320 (@stitch maTest14 0 320 (show every maTest14 0 = true from rfl) ma14At0) ma14At320) ma14At640) ma14At960) ma14At1280) ma14At1600) ma14At1920)⟩
  decide +kernel
end Interval.Crank.Nine.V0606
