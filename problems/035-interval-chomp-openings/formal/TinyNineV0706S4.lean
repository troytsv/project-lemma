import TinyNineV0706Data
open Interval.Rotor (Form Fits Matrix norm)
namespace Interval.Crank.Nine.V0706
open Interval.Rotor.Verify (Space Hop every subcheck base upto)
open Interval.Crank.Verify
set_option maxHeartbeats 0
set_option maxRecDepth 500000
private def maTest15 := maincheck model 7 6 15 (B07 15) (B06 15) (R (norm model 15)) (R (norm model 16)) (J 15)
private theorem ma15At0 : every (fun i => maTest15 (0+i)) 320 = true := by decide +kernel
private theorem ma15At320 : every (fun i => maTest15 (320+i)) 320 = true := by decide +kernel
private theorem ma15At640 : every (fun i => maTest15 (640+i)) 320 = true := by decide +kernel
private theorem ma15At960 : every (fun i => maTest15 (960+i)) 320 = true := by decide +kernel
private theorem ma15At1280 : every (fun i => maTest15 (1280+i)) 59 = true := by decide +kernel
private def suTest15 := subcheck model 7 6 15 (B07 15) (B06 15) (R (norm model 15)) (R (norm model 16)) (J 15)
private theorem su15At0 : every (fun i => suTest15 (0+i)) 500 = true := by decide +kernel
private theorem su15At500 : every (fun i => suTest15 (500+i)) 201 = true := by decide +kernel
theorem ok15 : node model 7 6 B07 B06 R J 15 := by
  unfold node gate
  apply (Bool.and_eq_true _ _).mpr
  refine ⟨(Bool.and_eq_true _ _).mpr ⟨?_, (@stitch suTest15 500 201 (@stitch suTest15 0 500 (show every suTest15 0 = true from rfl) su15At0) su15At500)⟩,(@stitch maTest15 1280 59 (@stitch maTest15 960 320 (@stitch maTest15 640 320 (@stitch maTest15 320 320 (@stitch maTest15 0 320 (show every maTest15 0 = true from rfl) ma15At0) ma15At320) ma15At640) ma15At960) ma15At1280)⟩
  decide +kernel
theorem ok16 : node model 7 6 B07 B06 R J 16 := by unfold node; decide +kernel
theorem ok17 : node model 7 6 B07 B06 R J 17 := by unfold node; decide +kernel
theorem ok18 : node model 7 6 B07 B06 R J 18 := by unfold node; decide +kernel
theorem ok19 : node model 7 6 B07 B06 R J 19 := by unfold node; decide +kernel
end Interval.Crank.Nine.V0706
