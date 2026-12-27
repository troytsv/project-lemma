import TinyNineV0606Data
open Interval.Rotor (Form Fits Matrix norm)
namespace Interval.Crank.Nine.V0606
open Interval.Rotor.Verify (Space Hop every subcheck base upto)
open Interval.Crank.Verify
set_option maxHeartbeats 0
set_option maxRecDepth 500000
private def maTest13 := maincheck model 6 6 13 (B06 13) (B06 13) (R (norm model 13)) (R (norm model 14)) (J 13)
private theorem ma13At0 : every (fun i => maTest13 (0+i)) 320 = true := by decide +kernel
private theorem ma13At320 : every (fun i => maTest13 (320+i)) 320 = true := by decide +kernel
private theorem ma13At640 : every (fun i => maTest13 (640+i)) 320 = true := by decide +kernel
private theorem ma13At960 : every (fun i => maTest13 (960+i)) 320 = true := by decide +kernel
private theorem ma13At1280 : every (fun i => maTest13 (1280+i)) 320 = true := by decide +kernel
private theorem ma13At1600 : every (fun i => maTest13 (1600+i)) 305 = true := by decide +kernel
private def suTest13 := subcheck model 6 6 13 (B06 13) (B06 13) (R (norm model 13)) (R (norm model 14)) (J 13)
private theorem su13At0 : every (fun i => suTest13 (0+i)) 500 = true := by decide +kernel
private theorem su13At500 : every (fun i => suTest13 (500+i)) 500 = true := by decide +kernel
private theorem su13At1000 : every (fun i => suTest13 (1000+i)) 500 = true := by decide +kernel
private theorem su13At1500 : every (fun i => suTest13 (1500+i)) 92 = true := by decide +kernel
theorem ok13 : node model 6 6 B06 B06 R J 13 := by
  unfold node gate
  apply (Bool.and_eq_true _ _).mpr
  refine ⟨(Bool.and_eq_true _ _).mpr ⟨?_, (@stitch suTest13 1500 92 (@stitch suTest13 1000 500 (@stitch suTest13 500 500 (@stitch suTest13 0 500 (show every suTest13 0 = true from rfl) su13At0) su13At500) su13At1000) su13At1500)⟩,(@stitch maTest13 1600 305 (@stitch maTest13 1280 320 (@stitch maTest13 960 320 (@stitch maTest13 640 320 (@stitch maTest13 320 320 (@stitch maTest13 0 320 (show every maTest13 0 = true from rfl) ma13At0) ma13At320) ma13At640) ma13At960) ma13At1280) ma13At1600)⟩
  decide +kernel
end Interval.Crank.Nine.V0606
