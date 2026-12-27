import TinyNineV0607Data
open Interval.Rotor (Form Fits Matrix norm)
namespace Interval.Crank.Nine.V0607
open Interval.Rotor.Verify (Space Hop every subcheck base upto)
open Interval.Crank.Verify
set_option maxHeartbeats 0
set_option maxRecDepth 500000
private def maTest13 := maincheck model 6 7 13 (B06 13) (B06 13) (R (norm model 13)) (R (norm model 14)) (J 13)
private theorem ma13At0 : every (fun i => maTest13 (0+i)) 320 = true := by decide +kernel
private theorem ma13At320 : every (fun i => maTest13 (320+i)) 320 = true := by decide +kernel
private theorem ma13At640 : every (fun i => maTest13 (640+i)) 110 = true := by decide +kernel
private def suTest13 := subcheck model 6 7 13 (B06 13) (B06 13) (R (norm model 13)) (R (norm model 14)) (J 13)
private theorem su13At0 : every (fun i => suTest13 (0+i)) 500 = true := by decide +kernel
private theorem su13At500 : every (fun i => suTest13 (500+i)) 500 = true := by decide +kernel
private theorem su13At1000 : every (fun i => suTest13 (1000+i)) 500 = true := by decide +kernel
private theorem su13At1500 : every (fun i => suTest13 (1500+i)) 500 = true := by decide +kernel
private theorem su13At2000 : every (fun i => suTest13 (2000+i)) 500 = true := by decide +kernel
private theorem su13At2500 : every (fun i => suTest13 (2500+i)) 500 = true := by decide +kernel
private theorem su13At3000 : every (fun i => suTest13 (3000+i)) 500 = true := by decide +kernel
private theorem su13At3500 : every (fun i => suTest13 (3500+i)) 500 = true := by decide +kernel
private theorem su13At4000 : every (fun i => suTest13 (4000+i)) 500 = true := by decide +kernel
private theorem su13At4500 : every (fun i => suTest13 (4500+i)) 500 = true := by decide +kernel
private theorem su13At5000 : every (fun i => suTest13 (5000+i)) 500 = true := by decide +kernel
private theorem su13At5500 : every (fun i => suTest13 (5500+i)) 500 = true := by decide +kernel
private theorem su13At6000 : every (fun i => suTest13 (6000+i)) 500 = true := by decide +kernel
private theorem su13At6500 : every (fun i => suTest13 (6500+i)) 500 = true := by decide +kernel
private theorem su13At7000 : every (fun i => suTest13 (7000+i)) 500 = true := by decide +kernel
private theorem su13At7500 : every (fun i => suTest13 (7500+i)) 500 = true := by decide +kernel
private theorem su13At8000 : every (fun i => suTest13 (8000+i)) 500 = true := by decide +kernel
private theorem su13At8500 : every (fun i => suTest13 (8500+i)) 500 = true := by decide +kernel
private theorem su13At9000 : every (fun i => suTest13 (9000+i)) 401 = true := by decide +kernel
theorem ok13 : node model 6 7 B06 B06 R J 13 := by
  unfold node gate
  apply (Bool.and_eq_true _ _).mpr
  refine ⟨(Bool.and_eq_true _ _).mpr ⟨?_, (@stitch suTest13 9000 401 (@stitch suTest13 8500 500 (@stitch suTest13 8000 500 (@stitch suTest13 7500 500 (@stitch suTest13 7000 500 (@stitch suTest13 6500 500 (@stitch suTest13 6000 500 (@stitch suTest13 5500 500 (@stitch suTest13 5000 500 (@stitch suTest13 4500 500 (@stitch suTest13 4000 500 (@stitch suTest13 3500 500 (@stitch suTest13 3000 500 (@stitch suTest13 2500 500 (@stitch suTest13 2000 500 (@stitch suTest13 1500 500 (@stitch suTest13 1000 500 (@stitch suTest13 500 500 (@stitch suTest13 0 500 (show every suTest13 0 = true from rfl) su13At0) su13At500) su13At1000) su13At1500) su13At2000) su13At2500) su13At3000) su13At3500) su13At4000) su13At4500) su13At5000) su13At5500) su13At6000) su13At6500) su13At7000) su13At7500) su13At8000) su13At8500) su13At9000)⟩,(@stitch maTest13 640 110 (@stitch maTest13 320 320 (@stitch maTest13 0 320 (show every maTest13 0 = true from rfl) ma13At0) ma13At320) ma13At640)⟩
  decide +kernel
end Interval.Crank.Nine.V0607
