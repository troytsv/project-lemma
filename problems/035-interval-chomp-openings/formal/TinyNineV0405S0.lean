import TinyNineV0405Data
open Interval.Rotor (Form Fits Matrix norm)
namespace Interval.Crank.Nine.V0405
open Interval.Rotor.Verify (Space Hop every subcheck base upto)
open Interval.Crank.Verify
set_option maxHeartbeats 0
set_option maxRecDepth 500000
theorem ok0 : node model 4 5 B04 B04 R J 0 := by unfold node; decide +kernel
theorem ok1 : node model 4 5 B04 B04 R J 1 := by unfold node; decide +kernel
theorem ok2 : node model 4 5 B04 B04 R J 2 := by unfold node; decide +kernel
theorem ok3 : node model 4 5 B04 B04 R J 3 := by unfold node; decide +kernel
theorem ok4 : node model 4 5 B04 B04 R J 4 := by unfold node; decide +kernel
theorem ok5 : node model 4 5 B04 B04 R J 5 := by unfold node; decide +kernel
theorem ok6 : node model 4 5 B04 B04 R J 6 := by unfold node; decide +kernel
theorem ok7 : node model 4 5 B04 B04 R J 7 := by unfold node; decide +kernel
private def maTest8 := maincheck model 4 5 8 (B04 8) (B04 8) (R (norm model 8)) (R (norm model 9)) (J 8)
private theorem ma8At0 : every (fun i => maTest8 (0+i)) 320 = true := by decide +kernel
private theorem ma8At320 : every (fun i => maTest8 (320+i)) 214 = true := by decide +kernel
private def suTest8 := subcheck model 4 5 8 (B04 8) (B04 8) (R (norm model 8)) (R (norm model 9)) (J 8)
private theorem su8At0 : every (fun i => suTest8 (0+i)) 500 = true := by decide +kernel
private theorem su8At500 : every (fun i => suTest8 (500+i)) 500 = true := by decide +kernel
private theorem su8At1000 : every (fun i => suTest8 (1000+i)) 500 = true := by decide +kernel
private theorem su8At1500 : every (fun i => suTest8 (1500+i)) 500 = true := by decide +kernel
private theorem su8At2000 : every (fun i => suTest8 (2000+i)) 500 = true := by decide +kernel
private theorem su8At2500 : every (fun i => suTest8 (2500+i)) 268 = true := by decide +kernel
theorem ok8 : node model 4 5 B04 B04 R J 8 := by
  unfold node gate
  apply (Bool.and_eq_true _ _).mpr
  refine ⟨(Bool.and_eq_true _ _).mpr ⟨?_, (@stitch suTest8 2500 268 (@stitch suTest8 2000 500 (@stitch suTest8 1500 500 (@stitch suTest8 1000 500 (@stitch suTest8 500 500 (@stitch suTest8 0 500 (show every suTest8 0 = true from rfl) su8At0) su8At500) su8At1000) su8At1500) su8At2000) su8At2500)⟩,(@stitch maTest8 320 214 (@stitch maTest8 0 320 (show every maTest8 0 = true from rfl) ma8At0) ma8At320)⟩
  decide +kernel
end Interval.Crank.Nine.V0405
