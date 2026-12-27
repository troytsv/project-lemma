import TinyNineV0403Data
open Interval.Rotor (Form Fits Matrix norm)
namespace Interval.Crank.Nine.V0403
open Interval.Rotor.Verify (Space Hop every subcheck base upto)
open Interval.Crank.Verify
set_option maxHeartbeats 0
set_option maxRecDepth 500000
private def maTest11 := maincheck model 4 3 11 (B04 11) (B03 11) (R (norm model 11)) (R (norm model 12)) (J 11)
private theorem ma11At0 : every (fun i => maTest11 (0+i)) 320 = true := by decide +kernel
private theorem ma11At320 : every (fun i => maTest11 (320+i)) 320 = true := by decide +kernel
private theorem ma11At640 : every (fun i => maTest11 (640+i)) 320 = true := by decide +kernel
private theorem ma11At960 : every (fun i => maTest11 (960+i)) 320 = true := by decide +kernel
private theorem ma11At1280 : every (fun i => maTest11 (1280+i)) 320 = true := by decide +kernel
private theorem ma11At1600 : every (fun i => maTest11 (1600+i)) 22 = true := by decide +kernel
private def suTest11 := subcheck model 4 3 11 (B04 11) (B03 11) (R (norm model 11)) (R (norm model 12)) (J 11)
private theorem su11At0 : every (fun i => suTest11 (0+i)) 331 = true := by decide +kernel
theorem ok11 : node model 4 3 B04 B03 R J 11 := by
  unfold node gate
  apply (Bool.and_eq_true _ _).mpr
  refine ⟨(Bool.and_eq_true _ _).mpr ⟨?_, (@stitch suTest11 0 331 (show every suTest11 0 = true from rfl) su11At0)⟩,(@stitch maTest11 1600 22 (@stitch maTest11 1280 320 (@stitch maTest11 960 320 (@stitch maTest11 640 320 (@stitch maTest11 320 320 (@stitch maTest11 0 320 (show every maTest11 0 = true from rfl) ma11At0) ma11At320) ma11At640) ma11At960) ma11At1280) ma11At1600)⟩
  decide +kernel
theorem ok12 : node model 4 3 B04 B03 R J 12 := by unfold node; decide +kernel
theorem ok13 : node model 4 3 B04 B03 R J 13 := by unfold node; decide +kernel
theorem ok14 : node model 4 3 B04 B03 R J 14 := by unfold node; decide +kernel
theorem ok15 : node model 4 3 B04 B03 R J 15 := by unfold node; decide +kernel
end Interval.Crank.Nine.V0403
