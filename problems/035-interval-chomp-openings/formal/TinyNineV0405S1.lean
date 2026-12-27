import TinyNineV0405Data
open Interval.Rotor (Form Fits Matrix norm)
namespace Interval.Crank.Nine.V0405
open Interval.Rotor.Verify (Space Hop every subcheck base upto)
open Interval.Crank.Verify
set_option maxHeartbeats 0
set_option maxRecDepth 500000
private def maTest9 := maincheck model 4 5 9 (B04 9) (B04 9) (R (norm model 9)) (R (norm model 10)) (J 9)
private theorem ma9At0 : every (fun i => maTest9 (0+i)) 320 = true := by decide +kernel
private theorem ma9At320 : every (fun i => maTest9 (320+i)) 320 = true := by decide +kernel
private theorem ma9At640 : every (fun i => maTest9 (640+i)) 60 = true := by decide +kernel
private def suTest9 := subcheck model 4 5 9 (B04 9) (B04 9) (R (norm model 9)) (R (norm model 10)) (J 9)
private theorem su9At0 : every (fun i => suTest9 (0+i)) 500 = true := by decide +kernel
private theorem su9At500 : every (fun i => suTest9 (500+i)) 500 = true := by decide +kernel
private theorem su9At1000 : every (fun i => suTest9 (1000+i)) 500 = true := by decide +kernel
private theorem su9At1500 : every (fun i => suTest9 (1500+i)) 500 = true := by decide +kernel
private theorem su9At2000 : every (fun i => suTest9 (2000+i)) 500 = true := by decide +kernel
private theorem su9At2500 : every (fun i => suTest9 (2500+i)) 500 = true := by decide +kernel
private theorem su9At3000 : every (fun i => suTest9 (3000+i)) 104 = true := by decide +kernel
theorem ok9 : node model 4 5 B04 B04 R J 9 := by
  unfold node gate
  apply (Bool.and_eq_true _ _).mpr
  refine ⟨(Bool.and_eq_true _ _).mpr ⟨?_, (@stitch suTest9 3000 104 (@stitch suTest9 2500 500 (@stitch suTest9 2000 500 (@stitch suTest9 1500 500 (@stitch suTest9 1000 500 (@stitch suTest9 500 500 (@stitch suTest9 0 500 (show every suTest9 0 = true from rfl) su9At0) su9At500) su9At1000) su9At1500) su9At2000) su9At2500) su9At3000)⟩,(@stitch maTest9 640 60 (@stitch maTest9 320 320 (@stitch maTest9 0 320 (show every maTest9 0 = true from rfl) ma9At0) ma9At320) ma9At640)⟩
  decide +kernel
private def maTest10 := maincheck model 4 5 10 (B04 10) (B04 10) (R (norm model 10)) (R (norm model 11)) (J 10)
private theorem ma10At0 : every (fun i => maTest10 (0+i)) 320 = true := by decide +kernel
private theorem ma10At320 : every (fun i => maTest10 (320+i)) 320 = true := by decide +kernel
private theorem ma10At640 : every (fun i => maTest10 (640+i)) 162 = true := by decide +kernel
private def suTest10 := subcheck model 4 5 10 (B04 10) (B04 10) (R (norm model 10)) (R (norm model 11)) (J 10)
private theorem su10At0 : every (fun i => suTest10 (0+i)) 500 = true := by decide +kernel
private theorem su10At500 : every (fun i => suTest10 (500+i)) 500 = true := by decide +kernel
private theorem su10At1000 : every (fun i => suTest10 (1000+i)) 500 = true := by decide +kernel
private theorem su10At1500 : every (fun i => suTest10 (1500+i)) 500 = true := by decide +kernel
private theorem su10At2000 : every (fun i => suTest10 (2000+i)) 500 = true := by decide +kernel
private theorem su10At2500 : every (fun i => suTest10 (2500+i)) 500 = true := by decide +kernel
private theorem su10At3000 : every (fun i => suTest10 (3000+i)) 500 = true := by decide +kernel
private theorem su10At3500 : every (fun i => suTest10 (3500+i)) 500 = true := by decide +kernel
private theorem su10At4000 : every (fun i => suTest10 (4000+i)) 500 = true := by decide +kernel
private theorem su10At4500 : every (fun i => suTest10 (4500+i)) 418 = true := by decide +kernel
theorem ok10 : node model 4 5 B04 B04 R J 10 := by
  unfold node gate
  apply (Bool.and_eq_true _ _).mpr
  refine ⟨(Bool.and_eq_true _ _).mpr ⟨?_, (@stitch suTest10 4500 418 (@stitch suTest10 4000 500 (@stitch suTest10 3500 500 (@stitch suTest10 3000 500 (@stitch suTest10 2500 500 (@stitch suTest10 2000 500 (@stitch suTest10 1500 500 (@stitch suTest10 1000 500 (@stitch suTest10 500 500 (@stitch suTest10 0 500 (show every suTest10 0 = true from rfl) su10At0) su10At500) su10At1000) su10At1500) su10At2000) su10At2500) su10At3000) su10At3500) su10At4000) su10At4500)⟩,(@stitch maTest10 640 162 (@stitch maTest10 320 320 (@stitch maTest10 0 320 (show every maTest10 0 = true from rfl) ma10At0) ma10At320) ma10At640)⟩
  decide +kernel
end Interval.Crank.Nine.V0405
