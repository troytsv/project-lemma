import TinyNineV0303Data
open Interval.Rotor (Form Fits Matrix norm)
namespace Interval.Crank.Nine.V0303
open Interval.Rotor.Verify (Space Hop every subcheck base upto)
open Interval.Crank.Verify
set_option maxHeartbeats 0
set_option maxRecDepth 500000
theorem ok0 : node model 3 3 B03 B03 R J 0 := by unfold node; decide +kernel
theorem ok1 : node model 3 3 B03 B03 R J 1 := by unfold node; decide +kernel
theorem ok2 : node model 3 3 B03 B03 R J 2 := by unfold node; decide +kernel
theorem ok3 : node model 3 3 B03 B03 R J 3 := by unfold node; decide +kernel
theorem ok4 : node model 3 3 B03 B03 R J 4 := by unfold node; decide +kernel
theorem ok5 : node model 3 3 B03 B03 R J 5 := by unfold node; decide +kernel
theorem ok6 : node model 3 3 B03 B03 R J 6 := by unfold node; decide +kernel
private def maTest7 := maincheck model 3 3 7 (B03 7) (B03 7) (R (norm model 7)) (R (norm model 8)) (J 7)
private theorem ma7At0 : every (fun i => maTest7 (0+i)) 320 = true := by decide +kernel
private theorem ma7At320 : every (fun i => maTest7 (320+i)) 320 = true := by decide +kernel
private theorem ma7At640 : every (fun i => maTest7 (640+i)) 315 = true := by decide +kernel
private def suTest7 := subcheck model 3 3 7 (B03 7) (B03 7) (R (norm model 7)) (R (norm model 8)) (J 7)
private theorem su7At0 : every (fun i => suTest7 (0+i)) 500 = true := by decide +kernel
private theorem su7At500 : every (fun i => suTest7 (500+i)) 500 = true := by decide +kernel
private theorem su7At1000 : every (fun i => suTest7 (1000+i)) 96 = true := by decide +kernel
theorem ok7 : node model 3 3 B03 B03 R J 7 := by
  unfold node gate
  apply (Bool.and_eq_true _ _).mpr
  refine ⟨(Bool.and_eq_true _ _).mpr ⟨?_, (@stitch suTest7 1000 96 (@stitch suTest7 500 500 (@stitch suTest7 0 500 (show every suTest7 0 = true from rfl) su7At0) su7At500) su7At1000)⟩,(@stitch maTest7 640 315 (@stitch maTest7 320 320 (@stitch maTest7 0 320 (show every maTest7 0 = true from rfl) ma7At0) ma7At320) ma7At640)⟩
  decide +kernel
private def maTest8 := maincheck model 3 3 8 (B03 8) (B03 8) (R (norm model 8)) (R (norm model 9)) (J 8)
private theorem ma8At0 : every (fun i => maTest8 (0+i)) 320 = true := by decide +kernel
private theorem ma8At320 : every (fun i => maTest8 (320+i)) 320 = true := by decide +kernel
private theorem ma8At640 : every (fun i => maTest8 (640+i)) 320 = true := by decide +kernel
private theorem ma8At960 : every (fun i => maTest8 (960+i)) 320 = true := by decide +kernel
private theorem ma8At1280 : every (fun i => maTest8 (1280+i)) 77 = true := by decide +kernel
private def suTest8 := subcheck model 3 3 8 (B03 8) (B03 8) (R (norm model 8)) (R (norm model 9)) (J 8)
private theorem su8At0 : every (fun i => suTest8 (0+i)) 500 = true := by decide +kernel
private theorem su8At500 : every (fun i => suTest8 (500+i)) 330 = true := by decide +kernel
theorem ok8 : node model 3 3 B03 B03 R J 8 := by
  unfold node gate
  apply (Bool.and_eq_true _ _).mpr
  refine ⟨(Bool.and_eq_true _ _).mpr ⟨?_, (@stitch suTest8 500 330 (@stitch suTest8 0 500 (show every suTest8 0 = true from rfl) su8At0) su8At500)⟩,(@stitch maTest8 1280 77 (@stitch maTest8 960 320 (@stitch maTest8 640 320 (@stitch maTest8 320 320 (@stitch maTest8 0 320 (show every maTest8 0 = true from rfl) ma8At0) ma8At320) ma8At640) ma8At960) ma8At1280)⟩
  decide +kernel
end Interval.Crank.Nine.V0303
