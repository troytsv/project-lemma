import TinyNineV0607Data
open Interval.Rotor (Form Fits Matrix norm)
namespace Interval.Crank.Nine.V0607
open Interval.Rotor.Verify (Space Hop every subcheck base upto)
open Interval.Crank.Verify
set_option maxHeartbeats 0
set_option maxRecDepth 500000
private def maTest14 := maincheck model 6 7 14 (B06 14) (B06 14) (R (norm model 14)) (R (norm model 15)) (J 14)
private theorem ma14At0 : every (fun i => maTest14 (0+i)) 320 = true := by decide +kernel
private theorem ma14At320 : every (fun i => maTest14 (320+i)) 320 = true := by decide +kernel
private theorem ma14At640 : every (fun i => maTest14 (640+i)) 160 = true := by decide +kernel
private def suTest14 := subcheck model 6 7 14 (B06 14) (B06 14) (R (norm model 14)) (R (norm model 15)) (J 14)
private theorem su14At0 : every (fun i => suTest14 (0+i)) 500 = true := by decide +kernel
private theorem su14At500 : every (fun i => suTest14 (500+i)) 500 = true := by decide +kernel
private theorem su14At1000 : every (fun i => suTest14 (1000+i)) 500 = true := by decide +kernel
private theorem su14At1500 : every (fun i => suTest14 (1500+i)) 500 = true := by decide +kernel
private theorem su14At2000 : every (fun i => suTest14 (2000+i)) 500 = true := by decide +kernel
private theorem su14At2500 : every (fun i => suTest14 (2500+i)) 500 = true := by decide +kernel
private theorem su14At3000 : every (fun i => suTest14 (3000+i)) 500 = true := by decide +kernel
private theorem su14At3500 : every (fun i => suTest14 (3500+i)) 500 = true := by decide +kernel
private theorem su14At4000 : every (fun i => suTest14 (4000+i)) 500 = true := by decide +kernel
private theorem su14At4500 : every (fun i => suTest14 (4500+i)) 500 = true := by decide +kernel
private theorem su14At5000 : every (fun i => suTest14 (5000+i)) 500 = true := by decide +kernel
private theorem su14At5500 : every (fun i => suTest14 (5500+i)) 500 = true := by decide +kernel
private theorem su14At6000 : every (fun i => suTest14 (6000+i)) 500 = true := by decide +kernel
private theorem su14At6500 : every (fun i => suTest14 (6500+i)) 500 = true := by decide +kernel
private theorem su14At7000 : every (fun i => suTest14 (7000+i)) 500 = true := by decide +kernel
private theorem su14At7500 : every (fun i => suTest14 (7500+i)) 500 = true := by decide +kernel
private theorem su14At8000 : every (fun i => suTest14 (8000+i)) 500 = true := by decide +kernel
private theorem su14At8500 : every (fun i => suTest14 (8500+i)) 500 = true := by decide +kernel
private theorem su14At9000 : every (fun i => suTest14 (9000+i)) 8 = true := by decide +kernel
theorem ok14 : node model 6 7 B06 B06 R J 14 := by
  unfold node gate
  apply (Bool.and_eq_true _ _).mpr
  refine ⟨(Bool.and_eq_true _ _).mpr ⟨?_, (@stitch suTest14 9000 8 (@stitch suTest14 8500 500 (@stitch suTest14 8000 500 (@stitch suTest14 7500 500 (@stitch suTest14 7000 500 (@stitch suTest14 6500 500 (@stitch suTest14 6000 500 (@stitch suTest14 5500 500 (@stitch suTest14 5000 500 (@stitch suTest14 4500 500 (@stitch suTest14 4000 500 (@stitch suTest14 3500 500 (@stitch suTest14 3000 500 (@stitch suTest14 2500 500 (@stitch suTest14 2000 500 (@stitch suTest14 1500 500 (@stitch suTest14 1000 500 (@stitch suTest14 500 500 (@stitch suTest14 0 500 (show every suTest14 0 = true from rfl) su14At0) su14At500) su14At1000) su14At1500) su14At2000) su14At2500) su14At3000) su14At3500) su14At4000) su14At4500) su14At5000) su14At5500) su14At6000) su14At6500) su14At7000) su14At7500) su14At8000) su14At8500) su14At9000)⟩,(@stitch maTest14 640 160 (@stitch maTest14 320 320 (@stitch maTest14 0 320 (show every maTest14 0 = true from rfl) ma14At0) ma14At320) ma14At640)⟩
  decide +kernel
end Interval.Crank.Nine.V0607
