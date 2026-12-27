import TinyNineV0202Data
open Interval.Rotor (Form Fits Matrix norm)
namespace Interval.Crank.Nine.V0202
open Interval.Rotor.Verify (Space Hop every subcheck base upto)
open Interval.Crank.Verify
set_option maxHeartbeats 0
set_option maxRecDepth 500000
theorem ok0 : node model 2 2 B02 B02 R J 0 := by unfold node; decide +kernel
theorem ok1 : node model 2 2 B02 B02 R J 1 := by unfold node; decide +kernel
theorem ok2 : node model 2 2 B02 B02 R J 2 := by unfold node; decide +kernel
theorem ok3 : node model 2 2 B02 B02 R J 3 := by unfold node; decide +kernel
theorem ok4 : node model 2 2 B02 B02 R J 4 := by unfold node; decide +kernel
theorem ok5 : node model 2 2 B02 B02 R J 5 := by unfold node; decide +kernel
theorem ok6 : node model 2 2 B02 B02 R J 6 := by unfold node; decide +kernel
theorem ok7 : node model 2 2 B02 B02 R J 7 := by unfold node; decide +kernel
theorem ok8 : node model 2 2 B02 B02 R J 8 := by unfold node; decide +kernel
private def maTest9 := maincheck model 2 2 9 (B02 9) (B02 9) (R (norm model 9)) (R (norm model 10)) (J 9)
private theorem ma9At0 : every (fun i => maTest9 (0+i)) 320 = true := by decide +kernel
private theorem ma9At320 : every (fun i => maTest9 (320+i)) 320 = true := by decide +kernel
private theorem ma9At640 : every (fun i => maTest9 (640+i)) 320 = true := by decide +kernel
private theorem ma9At960 : every (fun i => maTest9 (960+i)) 320 = true := by decide +kernel
private theorem ma9At1280 : every (fun i => maTest9 (1280+i)) 210 = true := by decide +kernel
private def suTest9 := subcheck model 2 2 9 (B02 9) (B02 9) (R (norm model 9)) (R (norm model 10)) (J 9)
private theorem su9At0 : every (fun i => suTest9 (0+i)) 415 = true := by decide +kernel
theorem ok9 : node model 2 2 B02 B02 R J 9 := by
  unfold node gate
  apply (Bool.and_eq_true _ _).mpr
  refine ⟨(Bool.and_eq_true _ _).mpr ⟨?_, (@stitch suTest9 0 415 (show every suTest9 0 = true from rfl) su9At0)⟩,(@stitch maTest9 1280 210 (@stitch maTest9 960 320 (@stitch maTest9 640 320 (@stitch maTest9 320 320 (@stitch maTest9 0 320 (show every maTest9 0 = true from rfl) ma9At0) ma9At320) ma9At640) ma9At960) ma9At1280)⟩
  decide +kernel
private def maTest10 := maincheck model 2 2 10 (B02 10) (B02 10) (R (norm model 10)) (R (norm model 11)) (J 10)
private theorem ma10At0 : every (fun i => maTest10 (0+i)) 320 = true := by decide +kernel
private theorem ma10At320 : every (fun i => maTest10 (320+i)) 320 = true := by decide +kernel
private theorem ma10At640 : every (fun i => maTest10 (640+i)) 320 = true := by decide +kernel
private theorem ma10At960 : every (fun i => maTest10 (960+i)) 320 = true := by decide +kernel
private theorem ma10At1280 : every (fun i => maTest10 (1280+i)) 118 = true := by decide +kernel
private def suTest10 := subcheck model 2 2 10 (B02 10) (B02 10) (R (norm model 10)) (R (norm model 11)) (J 10)
private theorem su10At0 : every (fun i => suTest10 (0+i)) 500 = true := by decide +kernel
private theorem su10At500 : every (fun i => suTest10 (500+i)) 125 = true := by decide +kernel
theorem ok10 : node model 2 2 B02 B02 R J 10 := by
  unfold node gate
  apply (Bool.and_eq_true _ _).mpr
  refine ⟨(Bool.and_eq_true _ _).mpr ⟨?_, (@stitch suTest10 500 125 (@stitch suTest10 0 500 (show every suTest10 0 = true from rfl) su10At0) su10At500)⟩,(@stitch maTest10 1280 118 (@stitch maTest10 960 320 (@stitch maTest10 640 320 (@stitch maTest10 320 320 (@stitch maTest10 0 320 (show every maTest10 0 = true from rfl) ma10At0) ma10At320) ma10At640) ma10At960) ma10At1280)⟩
  decide +kernel
end Interval.Crank.Nine.V0202
