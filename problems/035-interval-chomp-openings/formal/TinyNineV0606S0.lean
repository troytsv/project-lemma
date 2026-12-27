import TinyNineV0606Data
open Interval.Rotor (Form Fits Matrix norm)
namespace Interval.Crank.Nine.V0606
open Interval.Rotor.Verify (Space Hop every subcheck base upto)
open Interval.Crank.Verify
set_option maxHeartbeats 0
set_option maxRecDepth 500000
theorem ok0 : node model 6 6 B06 B06 R J 0 := by unfold node; decide +kernel
theorem ok1 : node model 6 6 B06 B06 R J 1 := by unfold node; decide +kernel
theorem ok2 : node model 6 6 B06 B06 R J 2 := by unfold node; decide +kernel
theorem ok3 : node model 6 6 B06 B06 R J 3 := by unfold node; decide +kernel
theorem ok4 : node model 6 6 B06 B06 R J 4 := by unfold node; decide +kernel
theorem ok5 : node model 6 6 B06 B06 R J 5 := by unfold node; decide +kernel
theorem ok6 : node model 6 6 B06 B06 R J 6 := by unfold node; decide +kernel
theorem ok7 : node model 6 6 B06 B06 R J 7 := by unfold node; decide +kernel
theorem ok8 : node model 6 6 B06 B06 R J 8 := by unfold node; decide +kernel
theorem ok9 : node model 6 6 B06 B06 R J 9 := by unfold node; decide +kernel
private def maTest10 := maincheck model 6 6 10 (B06 10) (B06 10) (R (norm model 10)) (R (norm model 11)) (J 10)
private theorem ma10At0 : every (fun i => maTest10 (0+i)) 320 = true := by decide +kernel
private theorem ma10At320 : every (fun i => maTest10 (320+i)) 308 = true := by decide +kernel
private def suTest10 := subcheck model 6 6 10 (B06 10) (B06 10) (R (norm model 10)) (R (norm model 11)) (J 10)
private theorem su10At0 : every (fun i => suTest10 (0+i)) 500 = true := by decide +kernel
private theorem su10At500 : every (fun i => suTest10 (500+i)) 500 = true := by decide +kernel
private theorem su10At1000 : every (fun i => suTest10 (1000+i)) 500 = true := by decide +kernel
private theorem su10At1500 : every (fun i => suTest10 (1500+i)) 267 = true := by decide +kernel
theorem ok10 : node model 6 6 B06 B06 R J 10 := by
  unfold node gate
  apply (Bool.and_eq_true _ _).mpr
  refine ⟨(Bool.and_eq_true _ _).mpr ⟨?_, (@stitch suTest10 1500 267 (@stitch suTest10 1000 500 (@stitch suTest10 500 500 (@stitch suTest10 0 500 (show every suTest10 0 = true from rfl) su10At0) su10At500) su10At1000) su10At1500)⟩,(@stitch maTest10 320 308 (@stitch maTest10 0 320 (show every maTest10 0 = true from rfl) ma10At0) ma10At320)⟩
  decide +kernel
end Interval.Crank.Nine.V0606
