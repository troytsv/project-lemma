import TinyNineV0607Data
open Interval.Rotor (Form Fits Matrix norm)
namespace Interval.Crank.Nine.V0607
open Interval.Rotor.Verify (Space Hop every subcheck base upto)
open Interval.Crank.Verify
set_option maxHeartbeats 0
set_option maxRecDepth 500000
private def maTest11 := maincheck model 6 7 11 (B06 11) (B06 11) (R (norm model 11)) (R (norm model 12)) (J 11)
private theorem ma11At0 : every (fun i => maTest11 (0+i)) 320 = true := by decide +kernel
private theorem ma11At320 : every (fun i => maTest11 (320+i)) 87 = true := by decide +kernel
private def suTest11 := subcheck model 6 7 11 (B06 11) (B06 11) (R (norm model 11)) (R (norm model 12)) (J 11)
private theorem su11At0 : every (fun i => suTest11 (0+i)) 500 = true := by decide +kernel
private theorem su11At500 : every (fun i => suTest11 (500+i)) 500 = true := by decide +kernel
private theorem su11At1000 : every (fun i => suTest11 (1000+i)) 500 = true := by decide +kernel
private theorem su11At1500 : every (fun i => suTest11 (1500+i)) 500 = true := by decide +kernel
private theorem su11At2000 : every (fun i => suTest11 (2000+i)) 500 = true := by decide +kernel
private theorem su11At2500 : every (fun i => suTest11 (2500+i)) 500 = true := by decide +kernel
private theorem su11At3000 : every (fun i => suTest11 (3000+i)) 500 = true := by decide +kernel
private theorem su11At3500 : every (fun i => suTest11 (3500+i)) 461 = true := by decide +kernel
theorem ok11 : node model 6 7 B06 B06 R J 11 := by
  unfold node gate
  apply (Bool.and_eq_true _ _).mpr
  refine ⟨(Bool.and_eq_true _ _).mpr ⟨?_, (@stitch suTest11 3500 461 (@stitch suTest11 3000 500 (@stitch suTest11 2500 500 (@stitch suTest11 2000 500 (@stitch suTest11 1500 500 (@stitch suTest11 1000 500 (@stitch suTest11 500 500 (@stitch suTest11 0 500 (show every suTest11 0 = true from rfl) su11At0) su11At500) su11At1000) su11At1500) su11At2000) su11At2500) su11At3000) su11At3500)⟩,(@stitch maTest11 320 87 (@stitch maTest11 0 320 (show every maTest11 0 = true from rfl) ma11At0) ma11At320)⟩
  decide +kernel
end Interval.Crank.Nine.V0607
