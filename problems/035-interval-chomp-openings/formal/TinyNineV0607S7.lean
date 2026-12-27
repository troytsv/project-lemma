import TinyNineV0607Data
open Interval.Rotor (Form Fits Matrix norm)
namespace Interval.Crank.Nine.V0607
open Interval.Rotor.Verify (Space Hop every subcheck base upto)
open Interval.Crank.Verify
set_option maxHeartbeats 0
set_option maxRecDepth 500000
private def maTest17 := maincheck model 6 7 17 (B06 17) (B06 17) (R (norm model 17)) (R (norm model 18)) (J 17)
private theorem ma17At0 : every (fun i => maTest17 (0+i)) 320 = true := by decide +kernel
private theorem ma17At320 : every (fun i => maTest17 (320+i)) 78 = true := by decide +kernel
private def suTest17 := subcheck model 6 7 17 (B06 17) (B06 17) (R (norm model 17)) (R (norm model 18)) (J 17)
private theorem su17At0 : every (fun i => suTest17 (0+i)) 500 = true := by decide +kernel
private theorem su17At500 : every (fun i => suTest17 (500+i)) 500 = true := by decide +kernel
private theorem su17At1000 : every (fun i => suTest17 (1000+i)) 500 = true := by decide +kernel
private theorem su17At1500 : every (fun i => suTest17 (1500+i)) 500 = true := by decide +kernel
private theorem su17At2000 : every (fun i => suTest17 (2000+i)) 500 = true := by decide +kernel
private theorem su17At2500 : every (fun i => suTest17 (2500+i)) 500 = true := by decide +kernel
private theorem su17At3000 : every (fun i => suTest17 (3000+i)) 500 = true := by decide +kernel
private theorem su17At3500 : every (fun i => suTest17 (3500+i)) 500 = true := by decide +kernel
private theorem su17At4000 : every (fun i => suTest17 (4000+i)) 500 = true := by decide +kernel
private theorem su17At4500 : every (fun i => suTest17 (4500+i)) 500 = true := by decide +kernel
private theorem su17At5000 : every (fun i => suTest17 (5000+i)) 289 = true := by decide +kernel
theorem ok17 : node model 6 7 B06 B06 R J 17 := by
  unfold node gate
  apply (Bool.and_eq_true _ _).mpr
  refine ⟨(Bool.and_eq_true _ _).mpr ⟨?_, (@stitch suTest17 5000 289 (@stitch suTest17 4500 500 (@stitch suTest17 4000 500 (@stitch suTest17 3500 500 (@stitch suTest17 3000 500 (@stitch suTest17 2500 500 (@stitch suTest17 2000 500 (@stitch suTest17 1500 500 (@stitch suTest17 1000 500 (@stitch suTest17 500 500 (@stitch suTest17 0 500 (show every suTest17 0 = true from rfl) su17At0) su17At500) su17At1000) su17At1500) su17At2000) su17At2500) su17At3000) su17At3500) su17At4000) su17At4500) su17At5000)⟩,(@stitch maTest17 320 78 (@stitch maTest17 0 320 (show every maTest17 0 = true from rfl) ma17At0) ma17At320)⟩
  decide +kernel
theorem ok18 : node model 6 7 B06 B06 R J 18 := by unfold node; decide +kernel
theorem ok19 : node model 6 7 B06 B06 R J 19 := by unfold node; decide +kernel
end Interval.Crank.Nine.V0607
