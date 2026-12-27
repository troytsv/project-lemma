import TinyNineV0706Data
open Interval.Rotor (Form Fits Matrix norm)
namespace Interval.Crank.Nine.V0706
open Interval.Rotor.Verify (Space Hop every subcheck base upto)
open Interval.Crank.Verify
set_option maxHeartbeats 0
set_option maxRecDepth 500000
private def maTest13 := maincheck model 7 6 13 (B07 13) (B06 13) (R (norm model 13)) (R (norm model 14)) (J 13)
private theorem ma13At0 : every (fun i => maTest13 (0+i)) 320 = true := by decide +kernel
private theorem ma13At320 : every (fun i => maTest13 (320+i)) 320 = true := by decide +kernel
private theorem ma13At640 : every (fun i => maTest13 (640+i)) 320 = true := by decide +kernel
private theorem ma13At960 : every (fun i => maTest13 (960+i)) 320 = true := by decide +kernel
private theorem ma13At1280 : every (fun i => maTest13 (1280+i)) 320 = true := by decide +kernel
private theorem ma13At1600 : every (fun i => maTest13 (1600+i)) 320 = true := by decide +kernel
private theorem ma13At1920 : every (fun i => maTest13 (1920+i)) 320 = true := by decide +kernel
private theorem ma13At2240 : every (fun i => maTest13 (2240+i)) 226 = true := by decide +kernel
private def suTest13 := subcheck model 7 6 13 (B07 13) (B06 13) (R (norm model 13)) (R (norm model 14)) (J 13)
private theorem su13At0 : every (fun i => suTest13 (0+i)) 156 = true := by decide +kernel
theorem ok13 : node model 7 6 B07 B06 R J 13 := by
  unfold node gate
  apply (Bool.and_eq_true _ _).mpr
  refine ⟨(Bool.and_eq_true _ _).mpr ⟨?_, (@stitch suTest13 0 156 (show every suTest13 0 = true from rfl) su13At0)⟩,(@stitch maTest13 2240 226 (@stitch maTest13 1920 320 (@stitch maTest13 1600 320 (@stitch maTest13 1280 320 (@stitch maTest13 960 320 (@stitch maTest13 640 320 (@stitch maTest13 320 320 (@stitch maTest13 0 320 (show every maTest13 0 = true from rfl) ma13At0) ma13At320) ma13At640) ma13At960) ma13At1280) ma13At1600) ma13At1920) ma13At2240)⟩
  decide +kernel
private def maTest14 := maincheck model 7 6 14 (B07 14) (B06 14) (R (norm model 14)) (R (norm model 15)) (J 14)
private theorem ma14At0 : every (fun i => maTest14 (0+i)) 320 = true := by decide +kernel
private theorem ma14At320 : every (fun i => maTest14 (320+i)) 320 = true := by decide +kernel
private theorem ma14At640 : every (fun i => maTest14 (640+i)) 320 = true := by decide +kernel
private theorem ma14At960 : every (fun i => maTest14 (960+i)) 320 = true := by decide +kernel
private theorem ma14At1280 : every (fun i => maTest14 (1280+i)) 320 = true := by decide +kernel
private theorem ma14At1600 : every (fun i => maTest14 (1600+i)) 130 = true := by decide +kernel
private def suTest14 := subcheck model 7 6 14 (B07 14) (B06 14) (R (norm model 14)) (R (norm model 15)) (J 14)
private theorem su14At0 : every (fun i => suTest14 (0+i)) 381 = true := by decide +kernel
theorem ok14 : node model 7 6 B07 B06 R J 14 := by
  unfold node gate
  apply (Bool.and_eq_true _ _).mpr
  refine ⟨(Bool.and_eq_true _ _).mpr ⟨?_, (@stitch suTest14 0 381 (show every suTest14 0 = true from rfl) su14At0)⟩,(@stitch maTest14 1600 130 (@stitch maTest14 1280 320 (@stitch maTest14 960 320 (@stitch maTest14 640 320 (@stitch maTest14 320 320 (@stitch maTest14 0 320 (show every maTest14 0 = true from rfl) ma14At0) ma14At320) ma14At640) ma14At960) ma14At1280) ma14At1600)⟩
  decide +kernel
end Interval.Crank.Nine.V0706
