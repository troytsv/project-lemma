import WeftV1313Data
namespace Interval.Rotor.Weft.V1313
open Verify
set_option maxHeartbeats 0
set_option maxRecDepth 500000
private def mAt17 := maincheck coord 13 13 (spot 18 5) (B13 18) (B13 18) (R 18 5) (R 17 5) (J 18 5)
private theorem mAt17From0 : every (fun i => mAt17 (0+i)) 320 = true := by decide +kernel
private theorem mAt17From320 : every (fun i => mAt17 (320+i)) 320 = true := by decide +kernel
private theorem mAt17From640 : every (fun i => mAt17 (640+i)) 320 = true := by decide +kernel
private theorem mAt17From960 : every (fun i => mAt17 (960+i)) 320 = true := by decide +kernel
private theorem mAt17From1280 : every (fun i => mAt17 (1280+i)) 320 = true := by decide +kernel
private theorem mAt17From1600 : every (fun i => mAt17 (1600+i)) 53 = true := by decide +kernel
private def sAt17 := subcheck coord 13 13 (spot 18 5) (B13 18) (B13 18) (R 18 5) (R 17 5) (J 18 5)
private theorem sAt17From0 : every (fun i => sAt17 (0+i)) 520 = true := by decide +kernel
private theorem sAt17From520 : every (fun i => sAt17 (520+i)) 520 = true := by decide +kernel
private theorem sAt17From1040 : every (fun i => sAt17 (1040+i)) 520 = true := by decide +kernel
private theorem sAt17From1560 : every (fun i => sAt17 (1560+i)) 520 = true := by decide +kernel
private theorem sAt17From2080 : every (fun i => sAt17 (2080+i)) 520 = true := by decide +kernel
private theorem sAt17From2600 : every (fun i => sAt17 (2600+i)) 520 = true := by decide +kernel
private theorem sAt17From3120 : every (fun i => sAt17 (3120+i)) 520 = true := by decide +kernel
private theorem sAt17From3640 : every (fun i => sAt17 (3640+i)) 520 = true := by decide +kernel
private theorem sAt17From4160 : every (fun i => sAt17 (4160+i)) 314 = true := by decide +kernel
theorem o17 : test 13 13 B13 B13 R J 17 := by
  unfold test entry gate
  apply (Bool.and_eq_true _ _).mpr
  refine ⟨(Bool.and_eq_true _ _).mpr ⟨?_, (@stitch sAt17 4160 314 (@stitch sAt17 3640 520 (@stitch sAt17 3120 520 (@stitch sAt17 2600 520 (@stitch sAt17 2080 520 (@stitch sAt17 1560 520 (@stitch sAt17 1040 520 (@stitch sAt17 520 520 (@stitch sAt17 0 520 (show every sAt17 0 = true from rfl) sAt17From0) sAt17From520) sAt17From1040) sAt17From1560) sAt17From2080) sAt17From2600) sAt17From3120) sAt17From3640) sAt17From4160)⟩,(@stitch mAt17 1600 53 (@stitch mAt17 1280 320 (@stitch mAt17 960 320 (@stitch mAt17 640 320 (@stitch mAt17 320 320 (@stitch mAt17 0 320 (show every mAt17 0 = true from rfl) mAt17From0) mAt17From320) mAt17From640) mAt17From960) mAt17From1280) mAt17From1600)⟩
  decide +kernel
end Interval.Rotor.Weft.V1313
