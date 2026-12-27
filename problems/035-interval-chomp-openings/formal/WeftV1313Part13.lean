import WeftV1313Data
namespace Interval.Rotor.Weft.V1313
open Verify
set_option maxHeartbeats 0
set_option maxRecDepth 500000
private def mAt21 := maincheck coord 13 13 (spot 22 5) (B13 22) (B13 22) (R 22 5) (R 21 5) (J 22 5)
private theorem mAt21From0 : every (fun i => mAt21 (0+i)) 320 = true := by decide +kernel
private theorem mAt21From320 : every (fun i => mAt21 (320+i)) 320 = true := by decide +kernel
private theorem mAt21From640 : every (fun i => mAt21 (640+i)) 320 = true := by decide +kernel
private theorem mAt21From960 : every (fun i => mAt21 (960+i)) 320 = true := by decide +kernel
private theorem mAt21From1280 : every (fun i => mAt21 (1280+i)) 63 = true := by decide +kernel
private def sAt21 := subcheck coord 13 13 (spot 22 5) (B13 22) (B13 22) (R 22 5) (R 21 5) (J 22 5)
private theorem sAt21From0 : every (fun i => sAt21 (0+i)) 520 = true := by decide +kernel
private theorem sAt21From520 : every (fun i => sAt21 (520+i)) 520 = true := by decide +kernel
private theorem sAt21From1040 : every (fun i => sAt21 (1040+i)) 520 = true := by decide +kernel
private theorem sAt21From1560 : every (fun i => sAt21 (1560+i)) 520 = true := by decide +kernel
private theorem sAt21From2080 : every (fun i => sAt21 (2080+i)) 520 = true := by decide +kernel
private theorem sAt21From2600 : every (fun i => sAt21 (2600+i)) 520 = true := by decide +kernel
private theorem sAt21From3120 : every (fun i => sAt21 (3120+i)) 520 = true := by decide +kernel
private theorem sAt21From3640 : every (fun i => sAt21 (3640+i)) 520 = true := by decide +kernel
private theorem sAt21From4160 : every (fun i => sAt21 (4160+i)) 484 = true := by decide +kernel
theorem o21 : test 13 13 B13 B13 R J 21 := by
  unfold test entry gate
  apply (Bool.and_eq_true _ _).mpr
  refine ⟨(Bool.and_eq_true _ _).mpr ⟨?_, (@stitch sAt21 4160 484 (@stitch sAt21 3640 520 (@stitch sAt21 3120 520 (@stitch sAt21 2600 520 (@stitch sAt21 2080 520 (@stitch sAt21 1560 520 (@stitch sAt21 1040 520 (@stitch sAt21 520 520 (@stitch sAt21 0 520 (show every sAt21 0 = true from rfl) sAt21From0) sAt21From520) sAt21From1040) sAt21From1560) sAt21From2080) sAt21From2600) sAt21From3120) sAt21From3640) sAt21From4160)⟩,(@stitch mAt21 1280 63 (@stitch mAt21 960 320 (@stitch mAt21 640 320 (@stitch mAt21 320 320 (@stitch mAt21 0 320 (show every mAt21 0 = true from rfl) mAt21From0) mAt21From320) mAt21From640) mAt21From960) mAt21From1280)⟩
  decide +kernel
end Interval.Rotor.Weft.V1313
