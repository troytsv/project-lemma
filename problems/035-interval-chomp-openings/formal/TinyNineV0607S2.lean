import TinyNineV0607Data
open Interval.Rotor (Form Fits Matrix norm)
namespace Interval.Crank.Nine.V0607
open Interval.Rotor.Verify (Space Hop every subcheck base upto)
open Interval.Crank.Verify
set_option maxHeartbeats 0
set_option maxRecDepth 500000
private def maTest12 := maincheck model 6 7 12 (B06 12) (B06 12) (R (norm model 12)) (R (norm model 13)) (J 12)
private theorem ma12At0 : every (fun i => maTest12 (0+i)) 320 = true := by decide +kernel
private theorem ma12At320 : every (fun i => maTest12 (320+i)) 320 = true := by decide +kernel
private theorem ma12At640 : every (fun i => maTest12 (640+i)) 52 = true := by decide +kernel
private def suTest12 := subcheck model 6 7 12 (B06 12) (B06 12) (R (norm model 12)) (R (norm model 13)) (J 12)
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
private theorem su12At5000 : every (fun i => suTest12 (5000+i)) 500 = true := by decide +kernel
private theorem su12At5500 : every (fun i => suTest12 (5500+i)) 500 = true := by decide +kernel
private theorem su12At6000 : every (fun i => suTest12 (6000+i)) 500 = true := by decide +kernel
private theorem su12At6500 : every (fun i => suTest12 (6500+i)) 500 = true := by decide +kernel
private theorem su12At7000 : every (fun i => suTest12 (7000+i)) 500 = true := by decide +kernel
private theorem su12At7500 : every (fun i => suTest12 (7500+i)) 129 = true := by decide +kernel
theorem ok12 : node model 6 7 B06 B06 R J 12 := by
  unfold node gate
  apply (Bool.and_eq_true _ _).mpr
  refine ⟨(Bool.and_eq_true _ _).mpr ⟨?_, (@stitch suTest12 7500 129 (@stitch suTest12 7000 500 (@stitch suTest12 6500 500 (@stitch suTest12 6000 500 (@stitch suTest12 5500 500 (@stitch suTest12 5000 500 (@stitch suTest12 4500 500 (@stitch suTest12 4000 500 (@stitch suTest12 3500 500 (@stitch suTest12 3000 500 (@stitch suTest12 2500 500 (@stitch suTest12 2000 500 (@stitch suTest12 1500 500 (@stitch suTest12 1000 500 (@stitch suTest12 500 500 (@stitch suTest12 0 500 (show every suTest12 0 = true from rfl) su12At0) su12At500) su12At1000) su12At1500) su12At2000) su12At2500) su12At3000) su12At3500) su12At4000) su12At4500) su12At5000) su12At5500) su12At6000) su12At6500) su12At7000) su12At7500)⟩,(@stitch maTest12 640 52 (@stitch maTest12 320 320 (@stitch maTest12 0 320 (show every maTest12 0 = true from rfl) ma12At0) ma12At320) ma12At640)⟩
  decide +kernel
end Interval.Crank.Nine.V0607
