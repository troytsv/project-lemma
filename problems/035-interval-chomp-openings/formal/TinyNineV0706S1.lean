import TinyNineV0706Data
open Interval.Rotor (Form Fits Matrix norm)
namespace Interval.Crank.Nine.V0706
open Interval.Rotor.Verify (Space Hop every subcheck base upto)
open Interval.Crank.Verify
set_option maxHeartbeats 0
set_option maxRecDepth 500000
private def maTest11 := maincheck model 7 6 11 (B07 11) (B06 11) (R (norm model 11)) (R (norm model 12)) (J 11)
private theorem ma11At0 : every (fun i => maTest11 (0+i)) 320 = true := by decide +kernel
private theorem ma11At320 : every (fun i => maTest11 (320+i)) 320 = true := by decide +kernel
private theorem ma11At640 : every (fun i => maTest11 (640+i)) 320 = true := by decide +kernel
private theorem ma11At960 : every (fun i => maTest11 (960+i)) 320 = true := by decide +kernel
private theorem ma11At1280 : every (fun i => maTest11 (1280+i)) 320 = true := by decide +kernel
private theorem ma11At1600 : every (fun i => maTest11 (1600+i)) 320 = true := by decide +kernel
private theorem ma11At1920 : every (fun i => maTest11 (1920+i)) 210 = true := by decide +kernel
private def suTest11 := subcheck model 7 6 11 (B07 11) (B06 11) (R (norm model 11)) (R (norm model 12)) (J 11)
private theorem su11At0 : every (fun i => suTest11 (0+i)) 500 = true := by decide +kernel
private theorem su11At500 : every (fun i => suTest11 (500+i)) 246 = true := by decide +kernel
theorem ok11 : node model 7 6 B07 B06 R J 11 := by
  unfold node gate
  apply (Bool.and_eq_true _ _).mpr
  refine ⟨(Bool.and_eq_true _ _).mpr ⟨?_, (@stitch suTest11 500 246 (@stitch suTest11 0 500 (show every suTest11 0 = true from rfl) su11At0) su11At500)⟩,(@stitch maTest11 1920 210 (@stitch maTest11 1600 320 (@stitch maTest11 1280 320 (@stitch maTest11 960 320 (@stitch maTest11 640 320 (@stitch maTest11 320 320 (@stitch maTest11 0 320 (show every maTest11 0 = true from rfl) ma11At0) ma11At320) ma11At640) ma11At960) ma11At1280) ma11At1600) ma11At1920)⟩
  decide +kernel
end Interval.Crank.Nine.V0706
