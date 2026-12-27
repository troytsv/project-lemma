import WeftV1514Data
namespace Interval.Rotor.Weft.V1514
open Verify
set_option maxHeartbeats 0
set_option maxRecDepth 500000
private def mAt8 := maincheck coord 15 14 (spot 9 5) (B15 9) (B14 9) (R 9 5) (R 8 5) (J 9 5)
private theorem mAt8From0 : every (fun i => mAt8 (0+i)) 320 = true := by decide +kernel
private theorem mAt8From320 : every (fun i => mAt8 (320+i)) 320 = true := by decide +kernel
private theorem mAt8From640 : every (fun i => mAt8 (640+i)) 320 = true := by decide +kernel
private theorem mAt8From960 : every (fun i => mAt8 (960+i)) 320 = true := by decide +kernel
private theorem mAt8From1280 : every (fun i => mAt8 (1280+i)) 262 = true := by decide +kernel
private def sAt8 := subcheck coord 15 14 (spot 9 5) (B15 9) (B14 9) (R 9 5) (R 8 5) (J 9 5)
private theorem sAt8From0 : every (fun i => sAt8 (0+i)) 520 = true := by decide +kernel
private theorem sAt8From520 : every (fun i => sAt8 (520+i)) 497 = true := by decide +kernel
theorem o8 : test 15 14 B15 B14 R J 8 := by
  unfold test entry gate
  apply (Bool.and_eq_true _ _).mpr
  refine ⟨(Bool.and_eq_true _ _).mpr ⟨?_, (@stitch sAt8 520 497 (@stitch sAt8 0 520 (show every sAt8 0 = true from rfl) sAt8From0) sAt8From520)⟩,(@stitch mAt8 1280 262 (@stitch mAt8 960 320 (@stitch mAt8 640 320 (@stitch mAt8 320 320 (@stitch mAt8 0 320 (show every mAt8 0 = true from rfl) mAt8From0) mAt8From320) mAt8From640) mAt8From960) mAt8From1280)⟩
  decide +kernel
private def mAt9 := maincheck coord 15 14 (spot 10 5) (B15 10) (B14 10) (R 10 5) (R 9 5) (J 10 5)
private theorem mAt9From0 : every (fun i => mAt9 (0+i)) 320 = true := by decide +kernel
private theorem mAt9From320 : every (fun i => mAt9 (320+i)) 320 = true := by decide +kernel
private theorem mAt9From640 : every (fun i => mAt9 (640+i)) 320 = true := by decide +kernel
private theorem mAt9From960 : every (fun i => mAt9 (960+i)) 320 = true := by decide +kernel
private theorem mAt9From1280 : every (fun i => mAt9 (1280+i)) 233 = true := by decide +kernel
private def sAt9 := subcheck coord 15 14 (spot 10 5) (B15 10) (B14 10) (R 10 5) (R 9 5) (J 10 5)
private theorem sAt9From0 : every (fun i => sAt9 (0+i)) 520 = true := by decide +kernel
private theorem sAt9From520 : every (fun i => sAt9 (520+i)) 520 = true := by decide +kernel
theorem o9 : test 15 14 B15 B14 R J 9 := by
  unfold test entry gate
  apply (Bool.and_eq_true _ _).mpr
  refine ⟨(Bool.and_eq_true _ _).mpr ⟨?_, (@stitch sAt9 520 520 (@stitch sAt9 0 520 (show every sAt9 0 = true from rfl) sAt9From0) sAt9From520)⟩,(@stitch mAt9 1280 233 (@stitch mAt9 960 320 (@stitch mAt9 640 320 (@stitch mAt9 320 320 (@stitch mAt9 0 320 (show every mAt9 0 = true from rfl) mAt9From0) mAt9From320) mAt9From640) mAt9From960) mAt9From1280)⟩
  decide +kernel
end Interval.Rotor.Weft.V1514
