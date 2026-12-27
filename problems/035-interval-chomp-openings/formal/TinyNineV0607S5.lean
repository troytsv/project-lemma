import TinyNineV0607Data
open Interval.Rotor (Form Fits Matrix norm)
namespace Interval.Crank.Nine.V0607
open Interval.Rotor.Verify (Space Hop every subcheck base upto)
open Interval.Crank.Verify
set_option maxHeartbeats 0
set_option maxRecDepth 500000
private def maTest15 := maincheck model 6 7 15 (B06 15) (B06 15) (R (norm model 15)) (R (norm model 16)) (J 15)
private theorem ma15At0 : every (fun i => maTest15 (0+i)) 320 = true := by decide +kernel
private theorem ma15At320 : every (fun i => maTest15 (320+i)) 320 = true := by decide +kernel
private theorem ma15At640 : every (fun i => maTest15 (640+i)) 253 = true := by decide +kernel
private def suTest15 := subcheck model 6 7 15 (B06 15) (B06 15) (R (norm model 15)) (R (norm model 16)) (J 15)
private theorem su15At0 : every (fun i => suTest15 (0+i)) 500 = true := by decide +kernel
private theorem su15At500 : every (fun i => suTest15 (500+i)) 500 = true := by decide +kernel
private theorem su15At1000 : every (fun i => suTest15 (1000+i)) 500 = true := by decide +kernel
private theorem su15At1500 : every (fun i => suTest15 (1500+i)) 500 = true := by decide +kernel
private theorem su15At2000 : every (fun i => suTest15 (2000+i)) 500 = true := by decide +kernel
private theorem su15At2500 : every (fun i => suTest15 (2500+i)) 500 = true := by decide +kernel
private theorem su15At3000 : every (fun i => suTest15 (3000+i)) 500 = true := by decide +kernel
private theorem su15At3500 : every (fun i => suTest15 (3500+i)) 500 = true := by decide +kernel
private theorem su15At4000 : every (fun i => suTest15 (4000+i)) 500 = true := by decide +kernel
private theorem su15At4500 : every (fun i => suTest15 (4500+i)) 500 = true := by decide +kernel
private theorem su15At5000 : every (fun i => suTest15 (5000+i)) 500 = true := by decide +kernel
private theorem su15At5500 : every (fun i => suTest15 (5500+i)) 500 = true := by decide +kernel
private theorem su15At6000 : every (fun i => suTest15 (6000+i)) 500 = true := by decide +kernel
private theorem su15At6500 : every (fun i => suTest15 (6500+i)) 500 = true := by decide +kernel
private theorem su15At7000 : every (fun i => suTest15 (7000+i)) 500 = true := by decide +kernel
private theorem su15At7500 : every (fun i => suTest15 (7500+i)) 500 = true := by decide +kernel
private theorem su15At8000 : every (fun i => suTest15 (8000+i)) 500 = true := by decide +kernel
private theorem su15At8500 : every (fun i => suTest15 (8500+i)) 500 = true := by decide +kernel
private theorem su15At9000 : every (fun i => suTest15 (9000+i)) 500 = true := by decide +kernel
private theorem su15At9500 : every (fun i => suTest15 (9500+i)) 500 = true := by decide +kernel
private theorem su15At10000 : every (fun i => suTest15 (10000+i)) 500 = true := by decide +kernel
private theorem su15At10500 : every (fun i => suTest15 (10500+i)) 53 = true := by decide +kernel
theorem ok15 : node model 6 7 B06 B06 R J 15 := by
  unfold node gate
  apply (Bool.and_eq_true _ _).mpr
  refine ⟨(Bool.and_eq_true _ _).mpr ⟨?_, (@stitch suTest15 10500 53 (@stitch suTest15 10000 500 (@stitch suTest15 9500 500 (@stitch suTest15 9000 500 (@stitch suTest15 8500 500 (@stitch suTest15 8000 500 (@stitch suTest15 7500 500 (@stitch suTest15 7000 500 (@stitch suTest15 6500 500 (@stitch suTest15 6000 500 (@stitch suTest15 5500 500 (@stitch suTest15 5000 500 (@stitch suTest15 4500 500 (@stitch suTest15 4000 500 (@stitch suTest15 3500 500 (@stitch suTest15 3000 500 (@stitch suTest15 2500 500 (@stitch suTest15 2000 500 (@stitch suTest15 1500 500 (@stitch suTest15 1000 500 (@stitch suTest15 500 500 (@stitch suTest15 0 500 (show every suTest15 0 = true from rfl) su15At0) su15At500) su15At1000) su15At1500) su15At2000) su15At2500) su15At3000) su15At3500) su15At4000) su15At4500) su15At5000) su15At5500) su15At6000) su15At6500) su15At7000) su15At7500) su15At8000) su15At8500) su15At9000) su15At9500) su15At10000) su15At10500)⟩,(@stitch maTest15 640 253 (@stitch maTest15 320 320 (@stitch maTest15 0 320 (show every maTest15 0 = true from rfl) ma15At0) ma15At320) ma15At640)⟩
  decide +kernel
end Interval.Crank.Nine.V0607
