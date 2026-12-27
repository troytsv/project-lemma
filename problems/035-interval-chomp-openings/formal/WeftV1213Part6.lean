import WeftV1213Data
namespace Interval.Rotor.Weft.V1213
open Verify
set_option maxHeartbeats 0
set_option maxRecDepth 500000
private def mAt19 := maincheck coord 12 13 (spot 20 5) (B12 20) (B12 20) (R 20 5) (R 19 5) (J 20 5)
private theorem mAt19From0 : every (fun i => mAt19 (0+i)) 320 = true := by decide +kernel
private theorem mAt19From320 : every (fun i => mAt19 (320+i)) 111 = true := by decide +kernel
private def sAt19 := subcheck coord 12 13 (spot 20 5) (B12 20) (B12 20) (R 20 5) (R 19 5) (J 20 5)
private theorem sAt19From0 : every (fun i => sAt19 (0+i)) 520 = true := by decide +kernel
private theorem sAt19From520 : every (fun i => sAt19 (520+i)) 520 = true := by decide +kernel
private theorem sAt19From1040 : every (fun i => sAt19 (1040+i)) 520 = true := by decide +kernel
private theorem sAt19From1560 : every (fun i => sAt19 (1560+i)) 520 = true := by decide +kernel
private theorem sAt19From2080 : every (fun i => sAt19 (2080+i)) 520 = true := by decide +kernel
private theorem sAt19From2600 : every (fun i => sAt19 (2600+i)) 520 = true := by decide +kernel
private theorem sAt19From3120 : every (fun i => sAt19 (3120+i)) 520 = true := by decide +kernel
private theorem sAt19From3640 : every (fun i => sAt19 (3640+i)) 3 = true := by decide +kernel
theorem o19 : test 12 13 B12 B12 R J 19 := by
  unfold test entry gate
  apply (Bool.and_eq_true _ _).mpr
  refine ⟨(Bool.and_eq_true _ _).mpr ⟨?_, (@stitch sAt19 3640 3 (@stitch sAt19 3120 520 (@stitch sAt19 2600 520 (@stitch sAt19 2080 520 (@stitch sAt19 1560 520 (@stitch sAt19 1040 520 (@stitch sAt19 520 520 (@stitch sAt19 0 520 (show every sAt19 0 = true from rfl) sAt19From0) sAt19From520) sAt19From1040) sAt19From1560) sAt19From2080) sAt19From2600) sAt19From3120) sAt19From3640)⟩,(@stitch mAt19 320 111 (@stitch mAt19 0 320 (show every mAt19 0 = true from rfl) mAt19From0) mAt19From320)⟩
  decide +kernel
private def mAt20 := maincheck coord 12 13 (spot 21 5) (B12 21) (B12 21) (R 21 5) (R 20 5) (J 21 5)
private theorem mAt20From0 : every (fun i => mAt20 (0+i)) 320 = true := by decide +kernel
private theorem mAt20From320 : every (fun i => mAt20 (320+i)) 16 = true := by decide +kernel
private def sAt20 := subcheck coord 12 13 (spot 21 5) (B12 21) (B12 21) (R 21 5) (R 20 5) (J 21 5)
private theorem sAt20From0 : every (fun i => sAt20 (0+i)) 520 = true := by decide +kernel
private theorem sAt20From520 : every (fun i => sAt20 (520+i)) 520 = true := by decide +kernel
private theorem sAt20From1040 : every (fun i => sAt20 (1040+i)) 520 = true := by decide +kernel
private theorem sAt20From1560 : every (fun i => sAt20 (1560+i)) 520 = true := by decide +kernel
private theorem sAt20From2080 : every (fun i => sAt20 (2080+i)) 297 = true := by decide +kernel
theorem o20 : test 12 13 B12 B12 R J 20 := by
  unfold test entry gate
  apply (Bool.and_eq_true _ _).mpr
  refine ⟨(Bool.and_eq_true _ _).mpr ⟨?_, (@stitch sAt20 2080 297 (@stitch sAt20 1560 520 (@stitch sAt20 1040 520 (@stitch sAt20 520 520 (@stitch sAt20 0 520 (show every sAt20 0 = true from rfl) sAt20From0) sAt20From520) sAt20From1040) sAt20From1560) sAt20From2080)⟩,(@stitch mAt20 320 16 (@stitch mAt20 0 320 (show every mAt20 0 = true from rfl) mAt20From0) mAt20From320)⟩
  decide +kernel
theorem o21 : test 12 13 B12 B12 R J 21 := by
  unfold test entry; decide +kernel
theorem o22 : test 12 13 B12 B12 R J 22 := by
  unfold test entry; decide +kernel
theorem o23 : test 12 13 B12 B12 R J 23 := by
  unfold test entry; decide +kernel
end Interval.Rotor.Weft.V1213
