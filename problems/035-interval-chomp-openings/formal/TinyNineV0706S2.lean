import TinyNineV0706Data
open Interval.Rotor (Form Fits Matrix norm)
namespace Interval.Crank.Nine.V0706
open Interval.Rotor.Verify (Space Hop every subcheck base upto)
open Interval.Crank.Verify
set_option maxHeartbeats 0
set_option maxRecDepth 500000
private def maTest12 := maincheck model 7 6 12 (B07 12) (B06 12) (R (norm model 12)) (R (norm model 13)) (J 12)
private theorem ma12At0 : every (fun i => maTest12 (0+i)) 320 = true := by decide +kernel
private theorem ma12At320 : every (fun i => maTest12 (320+i)) 320 = true := by decide +kernel
private theorem ma12At640 : every (fun i => maTest12 (640+i)) 320 = true := by decide +kernel
private theorem ma12At960 : every (fun i => maTest12 (960+i)) 320 = true := by decide +kernel
private theorem ma12At1280 : every (fun i => maTest12 (1280+i)) 320 = true := by decide +kernel
private theorem ma12At1600 : every (fun i => maTest12 (1600+i)) 320 = true := by decide +kernel
private theorem ma12At1920 : every (fun i => maTest12 (1920+i)) 320 = true := by decide +kernel
private theorem ma12At2240 : every (fun i => maTest12 (2240+i)) 320 = true := by decide +kernel
private theorem ma12At2560 : every (fun i => maTest12 (2560+i)) 318 = true := by decide +kernel
private def suTest12 := subcheck model 7 6 12 (B07 12) (B06 12) (R (norm model 12)) (R (norm model 13)) (J 12)
private theorem su12At0 : every (fun i => suTest12 (0+i)) 500 = true := by decide +kernel
private theorem su12At500 : every (fun i => suTest12 (500+i)) 476 = true := by decide +kernel
theorem ok12 : node model 7 6 B07 B06 R J 12 := by
  unfold node gate
  apply (Bool.and_eq_true _ _).mpr
  refine ⟨(Bool.and_eq_true _ _).mpr ⟨?_, (@stitch suTest12 500 476 (@stitch suTest12 0 500 (show every suTest12 0 = true from rfl) su12At0) su12At500)⟩,(@stitch maTest12 2560 318 (@stitch maTest12 2240 320 (@stitch maTest12 1920 320 (@stitch maTest12 1600 320 (@stitch maTest12 1280 320 (@stitch maTest12 960 320 (@stitch maTest12 640 320 (@stitch maTest12 320 320 (@stitch maTest12 0 320 (show every maTest12 0 = true from rfl) ma12At0) ma12At320) ma12At640) ma12At960) ma12At1280) ma12At1600) ma12At1920) ma12At2240) ma12At2560)⟩
  decide +kernel
end Interval.Crank.Nine.V0706
