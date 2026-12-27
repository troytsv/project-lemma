import WeftV1617Data
namespace Interval.Rotor.Weft.V1617
open Verify
set_option maxHeartbeats 0
set_option maxRecDepth 500000
private def mAt20 := maincheck coord 16 17 (spot 21 5) (B16 21) (B16 21) (R 21 5) (R 20 5) (J 21 5)
private theorem mAt20From0 : every (fun i => mAt20 (0+i)) 320 = true := by decide +kernel
private theorem mAt20From320 : every (fun i => mAt20 (320+i)) 246 = true := by decide +kernel
private def sAt20 := subcheck coord 16 17 (spot 21 5) (B16 21) (B16 21) (R 21 5) (R 20 5) (J 21 5)
private theorem sAt20From0 : every (fun i => sAt20 (0+i)) 520 = true := by decide +kernel
private theorem sAt20From520 : every (fun i => sAt20 (520+i)) 520 = true := by decide +kernel
private theorem sAt20From1040 : every (fun i => sAt20 (1040+i)) 520 = true := by decide +kernel
private theorem sAt20From1560 : every (fun i => sAt20 (1560+i)) 520 = true := by decide +kernel
private theorem sAt20From2080 : every (fun i => sAt20 (2080+i)) 520 = true := by decide +kernel
private theorem sAt20From2600 : every (fun i => sAt20 (2600+i)) 119 = true := by decide +kernel
theorem o20 : test 16 17 B16 B16 R J 20 := by
  unfold test entry gate
  apply (Bool.and_eq_true _ _).mpr
  refine ⟨(Bool.and_eq_true _ _).mpr ⟨?_, (@stitch sAt20 2600 119 (@stitch sAt20 2080 520 (@stitch sAt20 1560 520 (@stitch sAt20 1040 520 (@stitch sAt20 520 520 (@stitch sAt20 0 520 (show every sAt20 0 = true from rfl) sAt20From0) sAt20From520) sAt20From1040) sAt20From1560) sAt20From2080) sAt20From2600)⟩,(@stitch mAt20 320 246 (@stitch mAt20 0 320 (show every mAt20 0 = true from rfl) mAt20From0) mAt20From320)⟩
  decide +kernel
private def mAt21 := maincheck coord 16 17 (spot 22 5) (B16 22) (B16 22) (R 22 5) (R 21 5) (J 22 5)
private theorem mAt21From0 : every (fun i => mAt21 (0+i)) 320 = true := by decide +kernel
private theorem mAt21From320 : every (fun i => mAt21 (320+i)) 179 = true := by decide +kernel
private def sAt21 := subcheck coord 16 17 (spot 22 5) (B16 22) (B16 22) (R 22 5) (R 21 5) (J 22 5)
private theorem sAt21From0 : every (fun i => sAt21 (0+i)) 520 = true := by decide +kernel
private theorem sAt21From520 : every (fun i => sAt21 (520+i)) 520 = true := by decide +kernel
private theorem sAt21From1040 : every (fun i => sAt21 (1040+i)) 520 = true := by decide +kernel
private theorem sAt21From1560 : every (fun i => sAt21 (1560+i)) 520 = true := by decide +kernel
private theorem sAt21From2080 : every (fun i => sAt21 (2080+i)) 362 = true := by decide +kernel
theorem o21 : test 16 17 B16 B16 R J 21 := by
  unfold test entry gate
  apply (Bool.and_eq_true _ _).mpr
  refine ⟨(Bool.and_eq_true _ _).mpr ⟨?_, (@stitch sAt21 2080 362 (@stitch sAt21 1560 520 (@stitch sAt21 1040 520 (@stitch sAt21 520 520 (@stitch sAt21 0 520 (show every sAt21 0 = true from rfl) sAt21From0) sAt21From520) sAt21From1040) sAt21From1560) sAt21From2080)⟩,(@stitch mAt21 320 179 (@stitch mAt21 0 320 (show every mAt21 0 = true from rfl) mAt21From0) mAt21From320)⟩
  decide +kernel
private def mAt22 := maincheck coord 16 17 (spot 23 5) (B16 23) (B16 23) (R 23 5) (R 22 5) (J 23 5)
private theorem mAt22From0 : every (fun i => mAt22 (0+i)) 320 = true := by decide +kernel
private theorem mAt22From320 : every (fun i => mAt22 (320+i)) 138 = true := by decide +kernel
private def sAt22 := subcheck coord 16 17 (spot 23 5) (B16 23) (B16 23) (R 23 5) (R 22 5) (J 23 5)
private theorem sAt22From0 : every (fun i => sAt22 (0+i)) 520 = true := by decide +kernel
private theorem sAt22From520 : every (fun i => sAt22 (520+i)) 520 = true := by decide +kernel
private theorem sAt22From1040 : every (fun i => sAt22 (1040+i)) 520 = true := by decide +kernel
private theorem sAt22From1560 : every (fun i => sAt22 (1560+i)) 503 = true := by decide +kernel
theorem o22 : test 16 17 B16 B16 R J 22 := by
  unfold test entry gate
  apply (Bool.and_eq_true _ _).mpr
  refine ⟨(Bool.and_eq_true _ _).mpr ⟨?_, (@stitch sAt22 1560 503 (@stitch sAt22 1040 520 (@stitch sAt22 520 520 (@stitch sAt22 0 520 (show every sAt22 0 = true from rfl) sAt22From0) sAt22From520) sAt22From1040) sAt22From1560)⟩,(@stitch mAt22 320 138 (@stitch mAt22 0 320 (show every mAt22 0 = true from rfl) mAt22From0) mAt22From320)⟩
  decide +kernel
end Interval.Rotor.Weft.V1617
