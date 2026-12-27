import TinyNineV0404Data
open Interval.Rotor (Form Fits Matrix norm)
namespace Interval.Crank.Nine.V0404
open Interval.Rotor.Verify (Space Hop every subcheck base upto)
open Interval.Crank.Verify
set_option maxHeartbeats 0
set_option maxRecDepth 500000
private def maTest11 := maincheck model 4 4 11 (B04 11) (B04 11) (R (norm model 11)) (R (norm model 12)) (J 11)
private theorem ma11At0 : every (fun i => maTest11 (0+i)) 320 = true := by decide +kernel
private theorem ma11At320 : every (fun i => maTest11 (320+i)) 320 = true := by decide +kernel
private theorem ma11At640 : every (fun i => maTest11 (640+i)) 320 = true := by decide +kernel
private theorem ma11At960 : every (fun i => maTest11 (960+i)) 320 = true := by decide +kernel
private theorem ma11At1280 : every (fun i => maTest11 (1280+i)) 320 = true := by decide +kernel
private theorem ma11At1600 : every (fun i => maTest11 (1600+i)) 85 = true := by decide +kernel
private def suTest11 := subcheck model 4 4 11 (B04 11) (B04 11) (R (norm model 11)) (R (norm model 12)) (J 11)
private theorem su11At0 : every (fun i => suTest11 (0+i)) 500 = true := by decide +kernel
private theorem su11At500 : every (fun i => suTest11 (500+i)) 500 = true := by decide +kernel
private theorem su11At1000 : every (fun i => suTest11 (1000+i)) 500 = true := by decide +kernel
private theorem su11At1500 : every (fun i => suTest11 (1500+i)) 500 = true := by decide +kernel
private theorem su11At2000 : every (fun i => suTest11 (2000+i)) 500 = true := by decide +kernel
private theorem su11At2500 : every (fun i => suTest11 (2500+i)) 500 = true := by decide +kernel
private theorem su11At3000 : every (fun i => suTest11 (3000+i)) 62 = true := by decide +kernel
theorem ok11 : node model 4 4 B04 B04 R J 11 := by
  unfold node gate
  apply (Bool.and_eq_true _ _).mpr
  refine ⟨(Bool.and_eq_true _ _).mpr ⟨?_, (@stitch suTest11 3000 62 (@stitch suTest11 2500 500 (@stitch suTest11 2000 500 (@stitch suTest11 1500 500 (@stitch suTest11 1000 500 (@stitch suTest11 500 500 (@stitch suTest11 0 500 (show every suTest11 0 = true from rfl) su11At0) su11At500) su11At1000) su11At1500) su11At2000) su11At2500) su11At3000)⟩,(@stitch maTest11 1600 85 (@stitch maTest11 1280 320 (@stitch maTest11 960 320 (@stitch maTest11 640 320 (@stitch maTest11 320 320 (@stitch maTest11 0 320 (show every maTest11 0 = true from rfl) ma11At0) ma11At320) ma11At640) ma11At960) ma11At1280) ma11At1600)⟩
  decide +kernel
private def maTest12 := maincheck model 4 4 12 (B04 12) (B04 12) (R (norm model 12)) (R (norm model 13)) (J 12)
private theorem ma12At0 : every (fun i => maTest12 (0+i)) 320 = true := by decide +kernel
private theorem ma12At320 : every (fun i => maTest12 (320+i)) 320 = true := by decide +kernel
private theorem ma12At640 : every (fun i => maTest12 (640+i)) 320 = true := by decide +kernel
private theorem ma12At960 : every (fun i => maTest12 (960+i)) 268 = true := by decide +kernel
private def suTest12 := subcheck model 4 4 12 (B04 12) (B04 12) (R (norm model 12)) (R (norm model 13)) (J 12)
private theorem su12At0 : every (fun i => suTest12 (0+i)) 500 = true := by decide +kernel
private theorem su12At500 : every (fun i => suTest12 (500+i)) 500 = true := by decide +kernel
private theorem su12At1000 : every (fun i => suTest12 (1000+i)) 500 = true := by decide +kernel
private theorem su12At1500 : every (fun i => suTest12 (1500+i)) 500 = true := by decide +kernel
private theorem su12At2000 : every (fun i => suTest12 (2000+i)) 31 = true := by decide +kernel
theorem ok12 : node model 4 4 B04 B04 R J 12 := by
  unfold node gate
  apply (Bool.and_eq_true _ _).mpr
  refine ⟨(Bool.and_eq_true _ _).mpr ⟨?_, (@stitch suTest12 2000 31 (@stitch suTest12 1500 500 (@stitch suTest12 1000 500 (@stitch suTest12 500 500 (@stitch suTest12 0 500 (show every suTest12 0 = true from rfl) su12At0) su12At500) su12At1000) su12At1500) su12At2000)⟩,(@stitch maTest12 960 268 (@stitch maTest12 640 320 (@stitch maTest12 320 320 (@stitch maTest12 0 320 (show every maTest12 0 = true from rfl) ma12At0) ma12At320) ma12At640) ma12At960)⟩
  decide +kernel
end Interval.Crank.Nine.V0404
