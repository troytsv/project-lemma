import TinyNineV0302Data
open Interval.Rotor (Form Fits Matrix norm)
namespace Interval.Crank.Nine.V0302
open Interval.Rotor.Verify (Space Hop every subcheck base upto)
open Interval.Crank.Verify
set_option maxHeartbeats 0
set_option maxRecDepth 500000
private def maTest10 := maincheck model 3 2 10 (B03 10) (B02 10) (R (norm model 10)) (R (norm model 11)) (J 10)
private theorem ma10At0 : every (fun i => maTest10 (0+i)) 320 = true := by decide +kernel
private theorem ma10At320 : every (fun i => maTest10 (320+i)) 320 = true := by decide +kernel
private theorem ma10At640 : every (fun i => maTest10 (640+i)) 320 = true := by decide +kernel
private theorem ma10At960 : every (fun i => maTest10 (960+i)) 320 = true := by decide +kernel
private theorem ma10At1280 : every (fun i => maTest10 (1280+i)) 301 = true := by decide +kernel
private def suTest10 := subcheck model 3 2 10 (B03 10) (B02 10) (R (norm model 10)) (R (norm model 11)) (J 10)
private theorem su10At0 : every (fun i => suTest10 (0+i)) 463 = true := by decide +kernel
theorem ok10 : node model 3 2 B03 B02 R J 10 := by
  unfold node gate
  apply (Bool.and_eq_true _ _).mpr
  refine ⟨(Bool.and_eq_true _ _).mpr ⟨?_, (@stitch suTest10 0 463 (show every suTest10 0 = true from rfl) su10At0)⟩,(@stitch maTest10 1280 301 (@stitch maTest10 960 320 (@stitch maTest10 640 320 (@stitch maTest10 320 320 (@stitch maTest10 0 320 (show every maTest10 0 = true from rfl) ma10At0) ma10At320) ma10At640) ma10At960) ma10At1280)⟩
  decide +kernel
theorem ok11 : node model 3 2 B03 B02 R J 11 := by unfold node; decide +kernel
theorem ok12 : node model 3 2 B03 B02 R J 12 := by unfold node; decide +kernel
theorem ok13 : node model 3 2 B03 B02 R J 13 := by unfold node; decide +kernel
end Interval.Crank.Nine.V0302
