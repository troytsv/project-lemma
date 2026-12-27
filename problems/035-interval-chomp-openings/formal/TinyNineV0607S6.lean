import TinyNineV0607Data
open Interval.Rotor (Form Fits Matrix norm)
namespace Interval.Crank.Nine.V0607
open Interval.Rotor.Verify (Space Hop every subcheck base upto)
open Interval.Crank.Verify
set_option maxHeartbeats 0
set_option maxRecDepth 500000
private def maTest16 := maincheck model 6 7 16 (B06 16) (B06 16) (R (norm model 16)) (R (norm model 17)) (J 16)
private theorem ma16At0 : every (fun i => maTest16 (0+i)) 320 = true := by decide +kernel
private theorem ma16At320 : every (fun i => maTest16 (320+i)) 320 = true := by decide +kernel
private theorem ma16At640 : every (fun i => maTest16 (640+i)) 3 = true := by decide +kernel
private def suTest16 := subcheck model 6 7 16 (B06 16) (B06 16) (R (norm model 16)) (R (norm model 17)) (J 16)
private theorem su16At0 : every (fun i => suTest16 (0+i)) 500 = true := by decide +kernel
private theorem su16At500 : every (fun i => suTest16 (500+i)) 500 = true := by decide +kernel
private theorem su16At1000 : every (fun i => suTest16 (1000+i)) 500 = true := by decide +kernel
private theorem su16At1500 : every (fun i => suTest16 (1500+i)) 500 = true := by decide +kernel
private theorem su16At2000 : every (fun i => suTest16 (2000+i)) 500 = true := by decide +kernel
private theorem su16At2500 : every (fun i => suTest16 (2500+i)) 500 = true := by decide +kernel
private theorem su16At3000 : every (fun i => suTest16 (3000+i)) 500 = true := by decide +kernel
private theorem su16At3500 : every (fun i => suTest16 (3500+i)) 500 = true := by decide +kernel
private theorem su16At4000 : every (fun i => suTest16 (4000+i)) 500 = true := by decide +kernel
private theorem su16At4500 : every (fun i => suTest16 (4500+i)) 500 = true := by decide +kernel
private theorem su16At5000 : every (fun i => suTest16 (5000+i)) 500 = true := by decide +kernel
private theorem su16At5500 : every (fun i => suTest16 (5500+i)) 500 = true := by decide +kernel
private theorem su16At6000 : every (fun i => suTest16 (6000+i)) 500 = true := by decide +kernel
private theorem su16At6500 : every (fun i => suTest16 (6500+i)) 500 = true := by decide +kernel
private theorem su16At7000 : every (fun i => suTest16 (7000+i)) 500 = true := by decide +kernel
private theorem su16At7500 : every (fun i => suTest16 (7500+i)) 27 = true := by decide +kernel
theorem ok16 : node model 6 7 B06 B06 R J 16 := by
  unfold node gate
  apply (Bool.and_eq_true _ _).mpr
  refine ⟨(Bool.and_eq_true _ _).mpr ⟨?_, (@stitch suTest16 7500 27 (@stitch suTest16 7000 500 (@stitch suTest16 6500 500 (@stitch suTest16 6000 500 (@stitch suTest16 5500 500 (@stitch suTest16 5000 500 (@stitch suTest16 4500 500 (@stitch suTest16 4000 500 (@stitch suTest16 3500 500 (@stitch suTest16 3000 500 (@stitch suTest16 2500 500 (@stitch suTest16 2000 500 (@stitch suTest16 1500 500 (@stitch suTest16 1000 500 (@stitch suTest16 500 500 (@stitch suTest16 0 500 (show every suTest16 0 = true from rfl) su16At0) su16At500) su16At1000) su16At1500) su16At2000) su16At2500) su16At3000) su16At3500) su16At4000) su16At4500) su16At5000) su16At5500) su16At6000) su16At6500) su16At7000) su16At7500)⟩,(@stitch maTest16 640 3 (@stitch maTest16 320 320 (@stitch maTest16 0 320 (show every maTest16 0 = true from rfl) ma16At0) ma16At320) ma16At640)⟩
  decide +kernel
end Interval.Crank.Nine.V0607
