import TinyNineV0606Data
open Interval.Rotor (Form Fits Matrix norm)
namespace Interval.Crank.Nine.V0606
open Interval.Rotor.Verify (Space Hop every subcheck base upto)
open Interval.Crank.Verify
set_option maxHeartbeats 0
set_option maxRecDepth 500000
private def maTest12 := maincheck model 6 6 12 (B06 12) (B06 12) (R (norm model 12)) (R (norm model 13)) (J 12)
private theorem ma12At0 : every (fun i => maTest12 (0+i)) 320 = true := by decide +kernel
private theorem ma12At320 : every (fun i => maTest12 (320+i)) 320 = true := by decide +kernel
private theorem ma12At640 : every (fun i => maTest12 (640+i)) 320 = true := by decide +kernel
private theorem ma12At960 : every (fun i => maTest12 (960+i)) 320 = true := by decide +kernel
private theorem ma12At1280 : every (fun i => maTest12 (1280+i)) 102 = true := by decide +kernel
private def suTest12 := subcheck model 6 6 12 (B06 12) (B06 12) (R (norm model 12)) (R (norm model 13)) (J 12)
private theorem su12At0 : every (fun i => suTest12 (0+i)) 500 = true := by decide +kernel
private theorem su12At500 : every (fun i => suTest12 (500+i)) 500 = true := by decide +kernel
private theorem su12At1000 : every (fun i => suTest12 (1000+i)) 500 = true := by decide +kernel
private theorem su12At1500 : every (fun i => suTest12 (1500+i)) 500 = true := by decide +kernel
private theorem su12At2000 : every (fun i => suTest12 (2000+i)) 500 = true := by decide +kernel
private theorem su12At2500 : every (fun i => suTest12 (2500+i)) 500 = true := by decide +kernel
private theorem su12At3000 : every (fun i => suTest12 (3000+i)) 500 = true := by decide +kernel
private theorem su12At3500 : every (fun i => suTest12 (3500+i)) 500 = true := by decide +kernel
private theorem su12At4000 : every (fun i => suTest12 (4000+i)) 500 = true := by decide +kernel
private theorem su12At4500 : every (fun i => suTest12 (4500+i)) 500 = true := by decide +kernel
private theorem su12At5000 : every (fun i => suTest12 (5000+i)) 107 = true := by decide +kernel
theorem ok12 : node model 6 6 B06 B06 R J 12 := by
  unfold node gate
  apply (Bool.and_eq_true _ _).mpr
  refine ⟨(Bool.and_eq_true _ _).mpr ⟨?_, (@stitch suTest12 5000 107 (@stitch suTest12 4500 500 (@stitch suTest12 4000 500 (@stitch suTest12 3500 500 (@stitch suTest12 3000 500 (@stitch suTest12 2500 500 (@stitch suTest12 2000 500 (@stitch suTest12 1500 500 (@stitch suTest12 1000 500 (@stitch suTest12 500 500 (@stitch suTest12 0 500 (show every suTest12 0 = true from rfl) su12At0) su12At500) su12At1000) su12At1500) su12At2000) su12At2500) su12At3000) su12At3500) su12At4000) su12At4500) su12At5000)⟩,(@stitch maTest12 1280 102 (@stitch maTest12 960 320 (@stitch maTest12 640 320 (@stitch maTest12 320 320 (@stitch maTest12 0 320 (show every maTest12 0 = true from rfl) ma12At0) ma12At320) ma12At640) ma12At960) ma12At1280)⟩
  decide +kernel
end Interval.Crank.Nine.V0606
