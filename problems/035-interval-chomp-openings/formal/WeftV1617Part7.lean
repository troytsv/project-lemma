import WeftV1617Data
namespace Interval.Rotor.Weft.V1617
open Verify
set_option maxHeartbeats 0
set_option maxRecDepth 500000
private def mAt12 := maincheck coord 16 17 (spot 13 5) (B16 13) (B16 13) (R 13 5) (R 12 5) (J 13 5)
private theorem mAt12From0 : every (fun i => mAt12 (0+i)) 320 = true := by decide +kernel
private theorem mAt12From320 : every (fun i => mAt12 (320+i)) 269 = true := by decide +kernel
private def sAt12 := subcheck coord 16 17 (spot 13 5) (B16 13) (B16 13) (R 13 5) (R 12 5) (J 13 5)
private theorem sAt12From0 : every (fun i => sAt12 (0+i)) 520 = true := by decide +kernel
private theorem sAt12From520 : every (fun i => sAt12 (520+i)) 520 = true := by decide +kernel
private theorem sAt12From1040 : every (fun i => sAt12 (1040+i)) 520 = true := by decide +kernel
private theorem sAt12From1560 : every (fun i => sAt12 (1560+i)) 520 = true := by decide +kernel
private theorem sAt12From2080 : every (fun i => sAt12 (2080+i)) 520 = true := by decide +kernel
private theorem sAt12From2600 : every (fun i => sAt12 (2600+i)) 399 = true := by decide +kernel
theorem o12 : test 16 17 B16 B16 R J 12 := by
  unfold test entry gate
  apply (Bool.and_eq_true _ _).mpr
  refine ⟨(Bool.and_eq_true _ _).mpr ⟨?_, (@stitch sAt12 2600 399 (@stitch sAt12 2080 520 (@stitch sAt12 1560 520 (@stitch sAt12 1040 520 (@stitch sAt12 520 520 (@stitch sAt12 0 520 (show every sAt12 0 = true from rfl) sAt12From0) sAt12From520) sAt12From1040) sAt12From1560) sAt12From2080) sAt12From2600)⟩,(@stitch mAt12 320 269 (@stitch mAt12 0 320 (show every mAt12 0 = true from rfl) mAt12From0) mAt12From320)⟩
  decide +kernel
private def mAt13 := maincheck coord 16 17 (spot 14 5) (B16 14) (B16 14) (R 14 5) (R 13 5) (J 14 5)
private theorem mAt13From0 : every (fun i => mAt13 (0+i)) 320 = true := by decide +kernel
private theorem mAt13From320 : every (fun i => mAt13 (320+i)) 267 = true := by decide +kernel
private def sAt13 := subcheck coord 16 17 (spot 14 5) (B16 14) (B16 14) (R 14 5) (R 13 5) (J 14 5)
private theorem sAt13From0 : every (fun i => sAt13 (0+i)) 520 = true := by decide +kernel
private theorem sAt13From520 : every (fun i => sAt13 (520+i)) 520 = true := by decide +kernel
private theorem sAt13From1040 : every (fun i => sAt13 (1040+i)) 520 = true := by decide +kernel
private theorem sAt13From1560 : every (fun i => sAt13 (1560+i)) 520 = true := by decide +kernel
private theorem sAt13From2080 : every (fun i => sAt13 (2080+i)) 520 = true := by decide +kernel
private theorem sAt13From2600 : every (fun i => sAt13 (2600+i)) 373 = true := by decide +kernel
theorem o13 : test 16 17 B16 B16 R J 13 := by
  unfold test entry gate
  apply (Bool.and_eq_true _ _).mpr
  refine ⟨(Bool.and_eq_true _ _).mpr ⟨?_, (@stitch sAt13 2600 373 (@stitch sAt13 2080 520 (@stitch sAt13 1560 520 (@stitch sAt13 1040 520 (@stitch sAt13 520 520 (@stitch sAt13 0 520 (show every sAt13 0 = true from rfl) sAt13From0) sAt13From520) sAt13From1040) sAt13From1560) sAt13From2080) sAt13From2600)⟩,(@stitch mAt13 320 267 (@stitch mAt13 0 320 (show every mAt13 0 = true from rfl) mAt13From0) mAt13From320)⟩
  decide +kernel
end Interval.Rotor.Weft.V1617
