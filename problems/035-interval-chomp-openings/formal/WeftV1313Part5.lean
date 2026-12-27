import WeftV1313Data
namespace Interval.Rotor.Weft.V1313
open Verify
set_option maxHeartbeats 0
set_option maxRecDepth 500000
private def mAt12 := maincheck coord 13 13 (spot 13 5) (B13 13) (B13 13) (R 13 5) (R 12 5) (J 13 5)
private theorem mAt12From0 : every (fun i => mAt12 (0+i)) 320 = true := by decide +kernel
private theorem mAt12From320 : every (fun i => mAt12 (320+i)) 320 = true := by decide +kernel
private theorem mAt12From640 : every (fun i => mAt12 (640+i)) 310 = true := by decide +kernel
private def sAt12 := subcheck coord 13 13 (spot 13 5) (B13 13) (B13 13) (R 13 5) (R 12 5) (J 13 5)
private theorem sAt12From0 : every (fun i => sAt12 (0+i)) 520 = true := by decide +kernel
private theorem sAt12From520 : every (fun i => sAt12 (520+i)) 520 = true := by decide +kernel
private theorem sAt12From1040 : every (fun i => sAt12 (1040+i)) 520 = true := by decide +kernel
private theorem sAt12From1560 : every (fun i => sAt12 (1560+i)) 520 = true := by decide +kernel
private theorem sAt12From2080 : every (fun i => sAt12 (2080+i)) 358 = true := by decide +kernel
theorem o12 : test 13 13 B13 B13 R J 12 := by
  unfold test entry gate
  apply (Bool.and_eq_true _ _).mpr
  refine ⟨(Bool.and_eq_true _ _).mpr ⟨?_, (@stitch sAt12 2080 358 (@stitch sAt12 1560 520 (@stitch sAt12 1040 520 (@stitch sAt12 520 520 (@stitch sAt12 0 520 (show every sAt12 0 = true from rfl) sAt12From0) sAt12From520) sAt12From1040) sAt12From1560) sAt12From2080)⟩,(@stitch mAt12 640 310 (@stitch mAt12 320 320 (@stitch mAt12 0 320 (show every mAt12 0 = true from rfl) mAt12From0) mAt12From320) mAt12From640)⟩
  decide +kernel
private def mAt13 := maincheck coord 13 13 (spot 14 5) (B13 14) (B13 14) (R 14 5) (R 13 5) (J 14 5)
private theorem mAt13From0 : every (fun i => mAt13 (0+i)) 320 = true := by decide +kernel
private theorem mAt13From320 : every (fun i => mAt13 (320+i)) 320 = true := by decide +kernel
private theorem mAt13From640 : every (fun i => mAt13 (640+i)) 309 = true := by decide +kernel
private def sAt13 := subcheck coord 13 13 (spot 14 5) (B13 14) (B13 14) (R 14 5) (R 13 5) (J 14 5)
private theorem sAt13From0 : every (fun i => sAt13 (0+i)) 520 = true := by decide +kernel
private theorem sAt13From520 : every (fun i => sAt13 (520+i)) 520 = true := by decide +kernel
private theorem sAt13From1040 : every (fun i => sAt13 (1040+i)) 520 = true := by decide +kernel
private theorem sAt13From1560 : every (fun i => sAt13 (1560+i)) 520 = true := by decide +kernel
private theorem sAt13From2080 : every (fun i => sAt13 (2080+i)) 520 = true := by decide +kernel
private theorem sAt13From2600 : every (fun i => sAt13 (2600+i)) 520 = true := by decide +kernel
private theorem sAt13From3120 : every (fun i => sAt13 (3120+i)) 520 = true := by decide +kernel
private theorem sAt13From3640 : every (fun i => sAt13 (3640+i)) 362 = true := by decide +kernel
theorem o13 : test 13 13 B13 B13 R J 13 := by
  unfold test entry gate
  apply (Bool.and_eq_true _ _).mpr
  refine ⟨(Bool.and_eq_true _ _).mpr ⟨?_, (@stitch sAt13 3640 362 (@stitch sAt13 3120 520 (@stitch sAt13 2600 520 (@stitch sAt13 2080 520 (@stitch sAt13 1560 520 (@stitch sAt13 1040 520 (@stitch sAt13 520 520 (@stitch sAt13 0 520 (show every sAt13 0 = true from rfl) sAt13From0) sAt13From520) sAt13From1040) sAt13From1560) sAt13From2080) sAt13From2600) sAt13From3120) sAt13From3640)⟩,(@stitch mAt13 640 309 (@stitch mAt13 320 320 (@stitch mAt13 0 320 (show every mAt13 0 = true from rfl) mAt13From0) mAt13From320) mAt13From640)⟩
  decide +kernel
end Interval.Rotor.Weft.V1313
