import TinyNineV0404Data
open Interval.Rotor (Form Fits Matrix norm)
namespace Interval.Crank.Nine.V0404
open Interval.Rotor.Verify (Space Hop every subcheck base upto)
open Interval.Crank.Verify
set_option maxHeartbeats 0
set_option maxRecDepth 500000
private def maTest10 := maincheck model 4 4 10 (B04 10) (B04 10) (R (norm model 10)) (R (norm model 11)) (J 10)
private theorem ma10At0 : every (fun i => maTest10 (0+i)) 320 = true := by decide +kernel
private theorem ma10At320 : every (fun i => maTest10 (320+i)) 320 = true := by decide +kernel
private theorem ma10At640 : every (fun i => maTest10 (640+i)) 320 = true := by decide +kernel
private theorem ma10At960 : every (fun i => maTest10 (960+i)) 320 = true := by decide +kernel
private theorem ma10At1280 : every (fun i => maTest10 (1280+i)) 320 = true := by decide +kernel
private theorem ma10At1600 : every (fun i => maTest10 (1600+i)) 320 = true := by decide +kernel
private theorem ma10At1920 : every (fun i => maTest10 (1920+i)) 81 = true := by decide +kernel
private def suTest10 := subcheck model 4 4 10 (B04 10) (B04 10) (R (norm model 10)) (R (norm model 11)) (J 10)
private theorem su10At0 : every (fun i => suTest10 (0+i)) 500 = true := by decide +kernel
private theorem su10At500 : every (fun i => suTest10 (500+i)) 500 = true := by decide +kernel
private theorem su10At1000 : every (fun i => suTest10 (1000+i)) 500 = true := by decide +kernel
private theorem su10At1500 : every (fun i => suTest10 (1500+i)) 500 = true := by decide +kernel
private theorem su10At2000 : every (fun i => suTest10 (2000+i)) 500 = true := by decide +kernel
private theorem su10At2500 : every (fun i => suTest10 (2500+i)) 500 = true := by decide +kernel
private theorem su10At3000 : every (fun i => suTest10 (3000+i)) 466 = true := by decide +kernel
theorem ok10 : node model 4 4 B04 B04 R J 10 := by
  unfold node gate
  apply (Bool.and_eq_true _ _).mpr
  refine ⟨(Bool.and_eq_true _ _).mpr ⟨?_, (@stitch suTest10 3000 466 (@stitch suTest10 2500 500 (@stitch suTest10 2000 500 (@stitch suTest10 1500 500 (@stitch suTest10 1000 500 (@stitch suTest10 500 500 (@stitch suTest10 0 500 (show every suTest10 0 = true from rfl) su10At0) su10At500) su10At1000) su10At1500) su10At2000) su10At2500) su10At3000)⟩,(@stitch maTest10 1920 81 (@stitch maTest10 1600 320 (@stitch maTest10 1280 320 (@stitch maTest10 960 320 (@stitch maTest10 640 320 (@stitch maTest10 320 320 (@stitch maTest10 0 320 (show every maTest10 0 = true from rfl) ma10At0) ma10At320) ma10At640) ma10At960) ma10At1280) ma10At1600) ma10At1920)⟩
  decide +kernel
end Interval.Crank.Nine.V0404
