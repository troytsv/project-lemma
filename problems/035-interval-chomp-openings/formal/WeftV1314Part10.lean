import WeftV1314Data
namespace Interval.Rotor.Weft.V1314
open Verify
set_option maxHeartbeats 0
set_option maxRecDepth 500000
private def mAt20 := maincheck coord 13 14 (spot 21 5) (B13 21) (B13 21) (R 21 5) (R 20 5) (J 21 5)
private theorem mAt20From0 : every (fun i => mAt20 (0+i)) 320 = true := by decide +kernel
private theorem mAt20From320 : every (fun i => mAt20 (320+i)) 320 = true := by decide +kernel
private theorem mAt20From640 : every (fun i => mAt20 (640+i)) 320 = true := by decide +kernel
private theorem mAt20From960 : every (fun i => mAt20 (960+i)) 320 = true := by decide +kernel
private theorem mAt20From1280 : every (fun i => mAt20 (1280+i)) 110 = true := by decide +kernel
private def sAt20 := subcheck coord 13 14 (spot 21 5) (B13 21) (B13 21) (R 21 5) (R 20 5) (J 21 5)
private theorem sAt20From0 : every (fun i => sAt20 (0+i)) 520 = true := by decide +kernel
private theorem sAt20From520 : every (fun i => sAt20 (520+i)) 520 = true := by decide +kernel
private theorem sAt20From1040 : every (fun i => sAt20 (1040+i)) 520 = true := by decide +kernel
private theorem sAt20From1560 : every (fun i => sAt20 (1560+i)) 520 = true := by decide +kernel
private theorem sAt20From2080 : every (fun i => sAt20 (2080+i)) 520 = true := by decide +kernel
private theorem sAt20From2600 : every (fun i => sAt20 (2600+i)) 520 = true := by decide +kernel
private theorem sAt20From3120 : every (fun i => sAt20 (3120+i)) 47 = true := by decide +kernel
theorem o20 : test 13 14 B13 B13 R J 20 := by
  unfold test entry gate
  apply (Bool.and_eq_true _ _).mpr
  refine ⟨(Bool.and_eq_true _ _).mpr ⟨?_, (@stitch sAt20 3120 47 (@stitch sAt20 2600 520 (@stitch sAt20 2080 520 (@stitch sAt20 1560 520 (@stitch sAt20 1040 520 (@stitch sAt20 520 520 (@stitch sAt20 0 520 (show every sAt20 0 = true from rfl) sAt20From0) sAt20From520) sAt20From1040) sAt20From1560) sAt20From2080) sAt20From2600) sAt20From3120)⟩,(@stitch mAt20 1280 110 (@stitch mAt20 960 320 (@stitch mAt20 640 320 (@stitch mAt20 320 320 (@stitch mAt20 0 320 (show every mAt20 0 = true from rfl) mAt20From0) mAt20From320) mAt20From640) mAt20From960) mAt20From1280)⟩
  decide +kernel
private def mAt21 := maincheck coord 13 14 (spot 22 5) (B13 22) (B13 22) (R 22 5) (R 21 5) (J 22 5)
private theorem mAt21From0 : every (fun i => mAt21 (0+i)) 320 = true := by decide +kernel
private theorem mAt21From320 : every (fun i => mAt21 (320+i)) 320 = true := by decide +kernel
private theorem mAt21From640 : every (fun i => mAt21 (640+i)) 320 = true := by decide +kernel
private def sAt21 := subcheck coord 13 14 (spot 22 5) (B13 22) (B13 22) (R 22 5) (R 21 5) (J 22 5)
private theorem sAt21From0 : every (fun i => sAt21 (0+i)) 520 = true := by decide +kernel
private theorem sAt21From520 : every (fun i => sAt21 (520+i)) 520 = true := by decide +kernel
private theorem sAt21From1040 : every (fun i => sAt21 (1040+i)) 520 = true := by decide +kernel
private theorem sAt21From1560 : every (fun i => sAt21 (1560+i)) 462 = true := by decide +kernel
theorem o21 : test 13 14 B13 B13 R J 21 := by
  unfold test entry gate
  apply (Bool.and_eq_true _ _).mpr
  refine ⟨(Bool.and_eq_true _ _).mpr ⟨?_, (@stitch sAt21 1560 462 (@stitch sAt21 1040 520 (@stitch sAt21 520 520 (@stitch sAt21 0 520 (show every sAt21 0 = true from rfl) sAt21From0) sAt21From520) sAt21From1040) sAt21From1560)⟩,(@stitch mAt21 640 320 (@stitch mAt21 320 320 (@stitch mAt21 0 320 (show every mAt21 0 = true from rfl) mAt21From0) mAt21From320) mAt21From640)⟩
  decide +kernel
end Interval.Rotor.Weft.V1314
