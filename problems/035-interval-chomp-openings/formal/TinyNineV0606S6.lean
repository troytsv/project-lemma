import TinyNineV0606Data
open Interval.Rotor (Form Fits Matrix norm)
namespace Interval.Crank.Nine.V0606
open Interval.Rotor.Verify (Space Hop every subcheck base upto)
open Interval.Crank.Verify
set_option maxHeartbeats 0
set_option maxRecDepth 500000
private def maTest16 := maincheck model 6 6 16 (B06 16) (B06 16) (R (norm model 16)) (R (norm model 17)) (J 16)
private theorem ma16At0 : every (fun i => maTest16 (0+i)) 320 = true := by decide +kernel
private theorem ma16At320 : every (fun i => maTest16 (320+i)) 320 = true := by decide +kernel
private theorem ma16At640 : every (fun i => maTest16 (640+i)) 320 = true := by decide +kernel
private theorem ma16At960 : every (fun i => maTest16 (960+i)) 320 = true := by decide +kernel
private theorem ma16At1280 : every (fun i => maTest16 (1280+i)) 219 = true := by decide +kernel
private def suTest16 := subcheck model 6 6 16 (B06 16) (B06 16) (R (norm model 16)) (R (norm model 17)) (J 16)
private theorem su16At0 : every (fun i => suTest16 (0+i)) 500 = true := by decide +kernel
private theorem su16At500 : every (fun i => suTest16 (500+i)) 500 = true := by decide +kernel
private theorem su16At1000 : every (fun i => suTest16 (1000+i)) 500 = true := by decide +kernel
private theorem su16At1500 : every (fun i => suTest16 (1500+i)) 500 = true := by decide +kernel
private theorem su16At2000 : every (fun i => suTest16 (2000+i)) 179 = true := by decide +kernel
theorem ok16 : node model 6 6 B06 B06 R J 16 := by
  unfold node gate
  apply (Bool.and_eq_true _ _).mpr
  refine ⟨(Bool.and_eq_true _ _).mpr ⟨?_, (@stitch suTest16 2000 179 (@stitch suTest16 1500 500 (@stitch suTest16 1000 500 (@stitch suTest16 500 500 (@stitch suTest16 0 500 (show every suTest16 0 = true from rfl) su16At0) su16At500) su16At1000) su16At1500) su16At2000)⟩,(@stitch maTest16 1280 219 (@stitch maTest16 960 320 (@stitch maTest16 640 320 (@stitch maTest16 320 320 (@stitch maTest16 0 320 (show every maTest16 0 = true from rfl) ma16At0) ma16At320) ma16At640) ma16At960) ma16At1280)⟩
  decide +kernel
private def maTest17 := maincheck model 6 6 17 (B06 17) (B06 17) (R (norm model 17)) (R (norm model 18)) (J 17)
private theorem ma17At0 : every (fun i => maTest17 (0+i)) 320 = true := by decide +kernel
private theorem ma17At320 : every (fun i => maTest17 (320+i)) 320 = true := by decide +kernel
private theorem ma17At640 : every (fun i => maTest17 (640+i)) 320 = true := by decide +kernel
private theorem ma17At960 : every (fun i => maTest17 (960+i)) 252 = true := by decide +kernel
private def suTest17 := subcheck model 6 6 17 (B06 17) (B06 17) (R (norm model 17)) (R (norm model 18)) (J 17)
private theorem su17At0 : every (fun i => suTest17 (0+i)) 500 = true := by decide +kernel
private theorem su17At500 : every (fun i => suTest17 (500+i)) 500 = true := by decide +kernel
private theorem su17At1000 : every (fun i => suTest17 (1000+i)) 500 = true := by decide +kernel
private theorem su17At1500 : every (fun i => suTest17 (1500+i)) 79 = true := by decide +kernel
theorem ok17 : node model 6 6 B06 B06 R J 17 := by
  unfold node gate
  apply (Bool.and_eq_true _ _).mpr
  refine ⟨(Bool.and_eq_true _ _).mpr ⟨?_, (@stitch suTest17 1500 79 (@stitch suTest17 1000 500 (@stitch suTest17 500 500 (@stitch suTest17 0 500 (show every suTest17 0 = true from rfl) su17At0) su17At500) su17At1000) su17At1500)⟩,(@stitch maTest17 960 252 (@stitch maTest17 640 320 (@stitch maTest17 320 320 (@stitch maTest17 0 320 (show every maTest17 0 = true from rfl) ma17At0) ma17At320) ma17At640) ma17At960)⟩
  decide +kernel
end Interval.Crank.Nine.V0606
