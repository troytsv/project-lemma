import TinyNineV0504Data
open Interval.Rotor (Form Fits Matrix norm)
namespace Interval.Crank.Nine.V0504
open Interval.Rotor.Verify (Space Hop every subcheck base upto)
open Interval.Crank.Verify
set_option maxHeartbeats 0
set_option maxRecDepth 500000
private def maTest9 := maincheck model 5 4 9 (B05 9) (B04 9) (R (norm model 9)) (R (norm model 10)) (J 9)
private theorem ma9At0 : every (fun i => maTest9 (0+i)) 320 = true := by decide +kernel
private theorem ma9At320 : every (fun i => maTest9 (320+i)) 320 = true := by decide +kernel
private theorem ma9At640 : every (fun i => maTest9 (640+i)) 320 = true := by decide +kernel
private theorem ma9At960 : every (fun i => maTest9 (960+i)) 320 = true := by decide +kernel
private theorem ma9At1280 : every (fun i => maTest9 (1280+i)) 240 = true := by decide +kernel
private def suTest9 := subcheck model 5 4 9 (B05 9) (B04 9) (R (norm model 9)) (R (norm model 10)) (J 9)
private theorem su9At0 : every (fun i => suTest9 (0+i)) 500 = true := by decide +kernel
private theorem su9At500 : every (fun i => suTest9 (500+i)) 331 = true := by decide +kernel
theorem ok9 : node model 5 4 B05 B04 R J 9 := by
  unfold node gate
  apply (Bool.and_eq_true _ _).mpr
  refine ⟨(Bool.and_eq_true _ _).mpr ⟨?_, (@stitch suTest9 500 331 (@stitch suTest9 0 500 (show every suTest9 0 = true from rfl) su9At0) su9At500)⟩,(@stitch maTest9 1280 240 (@stitch maTest9 960 320 (@stitch maTest9 640 320 (@stitch maTest9 320 320 (@stitch maTest9 0 320 (show every maTest9 0 = true from rfl) ma9At0) ma9At320) ma9At640) ma9At960) ma9At1280)⟩
  decide +kernel
private def maTest10 := maincheck model 5 4 10 (B05 10) (B04 10) (R (norm model 10)) (R (norm model 11)) (J 10)
private theorem ma10At0 : every (fun i => maTest10 (0+i)) 320 = true := by decide +kernel
private theorem ma10At320 : every (fun i => maTest10 (320+i)) 320 = true := by decide +kernel
private theorem ma10At640 : every (fun i => maTest10 (640+i)) 320 = true := by decide +kernel
private theorem ma10At960 : every (fun i => maTest10 (960+i)) 320 = true := by decide +kernel
private theorem ma10At1280 : every (fun i => maTest10 (1280+i)) 69 = true := by decide +kernel
private def suTest10 := subcheck model 5 4 10 (B05 10) (B04 10) (R (norm model 10)) (R (norm model 11)) (J 10)
private theorem su10At0 : every (fun i => suTest10 (0+i)) 500 = true := by decide +kernel
private theorem su10At500 : every (fun i => suTest10 (500+i)) 500 = true := by decide +kernel
private theorem su10At1000 : every (fun i => suTest10 (1000+i)) 1 = true := by decide +kernel
theorem ok10 : node model 5 4 B05 B04 R J 10 := by
  unfold node gate
  apply (Bool.and_eq_true _ _).mpr
  refine ⟨(Bool.and_eq_true _ _).mpr ⟨?_, (@stitch suTest10 1000 1 (@stitch suTest10 500 500 (@stitch suTest10 0 500 (show every suTest10 0 = true from rfl) su10At0) su10At500) su10At1000)⟩,(@stitch maTest10 1280 69 (@stitch maTest10 960 320 (@stitch maTest10 640 320 (@stitch maTest10 320 320 (@stitch maTest10 0 320 (show every maTest10 0 = true from rfl) ma10At0) ma10At320) ma10At640) ma10At960) ma10At1280)⟩
  decide +kernel
theorem ok11 : node model 5 4 B05 B04 R J 11 := by unfold node; decide +kernel
end Interval.Crank.Nine.V0504
