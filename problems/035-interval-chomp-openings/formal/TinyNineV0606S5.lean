import TinyNineV0606Data
open Interval.Rotor (Form Fits Matrix norm)
namespace Interval.Crank.Nine.V0606
open Interval.Rotor.Verify (Space Hop every subcheck base upto)
open Interval.Crank.Verify
set_option maxHeartbeats 0
set_option maxRecDepth 500000
private def maTest15 := maincheck model 6 6 15 (B06 15) (B06 15) (R (norm model 15)) (R (norm model 16)) (J 15)
private theorem ma15At0 : every (fun i => maTest15 (0+i)) 320 = true := by decide +kernel
private theorem ma15At320 : every (fun i => maTest15 (320+i)) 320 = true := by decide +kernel
private theorem ma15At640 : every (fun i => maTest15 (640+i)) 320 = true := by decide +kernel
private theorem ma15At960 : every (fun i => maTest15 (960+i)) 320 = true := by decide +kernel
private theorem ma15At1280 : every (fun i => maTest15 (1280+i)) 320 = true := by decide +kernel
private theorem ma15At1600 : every (fun i => maTest15 (1600+i)) 275 = true := by decide +kernel
private def suTest15 := subcheck model 6 6 15 (B06 15) (B06 15) (R (norm model 15)) (R (norm model 16)) (J 15)
private theorem su15At0 : every (fun i => suTest15 (0+i)) 500 = true := by decide +kernel
private theorem su15At500 : every (fun i => suTest15 (500+i)) 500 = true := by decide +kernel
private theorem su15At1000 : every (fun i => suTest15 (1000+i)) 500 = true := by decide +kernel
private theorem su15At1500 : every (fun i => suTest15 (1500+i)) 500 = true := by decide +kernel
private theorem su15At2000 : every (fun i => suTest15 (2000+i)) 500 = true := by decide +kernel
private theorem su15At2500 : every (fun i => suTest15 (2500+i)) 166 = true := by decide +kernel
theorem ok15 : node model 6 6 B06 B06 R J 15 := by
  unfold node gate
  apply (Bool.and_eq_true _ _).mpr
  refine ⟨(Bool.and_eq_true _ _).mpr ⟨?_, (@stitch suTest15 2500 166 (@stitch suTest15 2000 500 (@stitch suTest15 1500 500 (@stitch suTest15 1000 500 (@stitch suTest15 500 500 (@stitch suTest15 0 500 (show every suTest15 0 = true from rfl) su15At0) su15At500) su15At1000) su15At1500) su15At2000) su15At2500)⟩,(@stitch maTest15 1600 275 (@stitch maTest15 1280 320 (@stitch maTest15 960 320 (@stitch maTest15 640 320 (@stitch maTest15 320 320 (@stitch maTest15 0 320 (show every maTest15 0 = true from rfl) ma15At0) ma15At320) ma15At640) ma15At960) ma15At1280) ma15At1600)⟩
  decide +kernel
end Interval.Crank.Nine.V0606
