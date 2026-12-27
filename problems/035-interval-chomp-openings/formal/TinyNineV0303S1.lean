import TinyNineV0303Data
open Interval.Rotor (Form Fits Matrix norm)
namespace Interval.Crank.Nine.V0303
open Interval.Rotor.Verify (Space Hop every subcheck base upto)
open Interval.Crank.Verify
set_option maxHeartbeats 0
set_option maxRecDepth 500000
private def maTest9 := maincheck model 3 3 9 (B03 9) (B03 9) (R (norm model 9)) (R (norm model 10)) (J 9)
private theorem ma9At0 : every (fun i => maTest9 (0+i)) 320 = true := by decide +kernel
private theorem ma9At320 : every (fun i => maTest9 (320+i)) 320 = true := by decide +kernel
private theorem ma9At640 : every (fun i => maTest9 (640+i)) 320 = true := by decide +kernel
private theorem ma9At960 : every (fun i => maTest9 (960+i)) 320 = true := by decide +kernel
private theorem ma9At1280 : every (fun i => maTest9 (1280+i)) 320 = true := by decide +kernel
private theorem ma9At1600 : every (fun i => maTest9 (1600+i)) 320 = true := by decide +kernel
private theorem ma9At1920 : every (fun i => maTest9 (1920+i)) 1 = true := by decide +kernel
private def suTest9 := subcheck model 3 3 9 (B03 9) (B03 9) (R (norm model 9)) (R (norm model 10)) (J 9)
private theorem su9At0 : every (fun i => suTest9 (0+i)) 500 = true := by decide +kernel
private theorem su9At500 : every (fun i => suTest9 (500+i)) 500 = true := by decide +kernel
private theorem su9At1000 : every (fun i => suTest9 (1000+i)) 57 = true := by decide +kernel
theorem ok9 : node model 3 3 B03 B03 R J 9 := by
  unfold node gate
  apply (Bool.and_eq_true _ _).mpr
  refine ⟨(Bool.and_eq_true _ _).mpr ⟨?_, (@stitch suTest9 1000 57 (@stitch suTest9 500 500 (@stitch suTest9 0 500 (show every suTest9 0 = true from rfl) su9At0) su9At500) su9At1000)⟩,(@stitch maTest9 1920 1 (@stitch maTest9 1600 320 (@stitch maTest9 1280 320 (@stitch maTest9 960 320 (@stitch maTest9 640 320 (@stitch maTest9 320 320 (@stitch maTest9 0 320 (show every maTest9 0 = true from rfl) ma9At0) ma9At320) ma9At640) ma9At960) ma9At1280) ma9At1600) ma9At1920)⟩
  decide +kernel
private def maTest10 := maincheck model 3 3 10 (B03 10) (B03 10) (R (norm model 10)) (R (norm model 11)) (J 10)
private theorem ma10At0 : every (fun i => maTest10 (0+i)) 320 = true := by decide +kernel
private theorem ma10At320 : every (fun i => maTest10 (320+i)) 320 = true := by decide +kernel
private theorem ma10At640 : every (fun i => maTest10 (640+i)) 320 = true := by decide +kernel
private theorem ma10At960 : every (fun i => maTest10 (960+i)) 320 = true := by decide +kernel
private theorem ma10At1280 : every (fun i => maTest10 (1280+i)) 320 = true := by decide +kernel
private theorem ma10At1600 : every (fun i => maTest10 (1600+i)) 320 = true := by decide +kernel
private theorem ma10At1920 : every (fun i => maTest10 (1920+i)) 136 = true := by decide +kernel
private def suTest10 := subcheck model 3 3 10 (B03 10) (B03 10) (R (norm model 10)) (R (norm model 11)) (J 10)
private theorem su10At0 : every (fun i => suTest10 (0+i)) 500 = true := by decide +kernel
private theorem su10At500 : every (fun i => suTest10 (500+i)) 500 = true := by decide +kernel
private theorem su10At1000 : every (fun i => suTest10 (1000+i)) 422 = true := by decide +kernel
theorem ok10 : node model 3 3 B03 B03 R J 10 := by
  unfold node gate
  apply (Bool.and_eq_true _ _).mpr
  refine ⟨(Bool.and_eq_true _ _).mpr ⟨?_, (@stitch suTest10 1000 422 (@stitch suTest10 500 500 (@stitch suTest10 0 500 (show every suTest10 0 = true from rfl) su10At0) su10At500) su10At1000)⟩,(@stitch maTest10 1920 136 (@stitch maTest10 1600 320 (@stitch maTest10 1280 320 (@stitch maTest10 960 320 (@stitch maTest10 640 320 (@stitch maTest10 320 320 (@stitch maTest10 0 320 (show every maTest10 0 = true from rfl) ma10At0) ma10At320) ma10At640) ma10At960) ma10At1280) ma10At1600) ma10At1920)⟩
  decide +kernel
end Interval.Crank.Nine.V0303
