import WeftV1313Data
namespace Interval.Rotor.Weft.V1313
open Verify
set_option maxHeartbeats 0
set_option maxRecDepth 500000
private def mAt19 := maincheck coord 13 13 (spot 20 5) (B13 20) (B13 20) (R 20 5) (R 19 5) (J 20 5)
private theorem mAt19From0 : every (fun i => mAt19 (0+i)) 320 = true := by decide +kernel
private theorem mAt19From320 : every (fun i => mAt19 (320+i)) 320 = true := by decide +kernel
private theorem mAt19From640 : every (fun i => mAt19 (640+i)) 320 = true := by decide +kernel
private theorem mAt19From960 : every (fun i => mAt19 (960+i)) 320 = true := by decide +kernel
private theorem mAt19From1280 : every (fun i => mAt19 (1280+i)) 320 = true := by decide +kernel
private theorem mAt19From1600 : every (fun i => mAt19 (1600+i)) 98 = true := by decide +kernel
private def sAt19 := subcheck coord 13 13 (spot 20 5) (B13 20) (B13 20) (R 20 5) (R 19 5) (J 20 5)
private theorem sAt19From0 : every (fun i => sAt19 (0+i)) 520 = true := by decide +kernel
private theorem sAt19From520 : every (fun i => sAt19 (520+i)) 520 = true := by decide +kernel
private theorem sAt19From1040 : every (fun i => sAt19 (1040+i)) 520 = true := by decide +kernel
private theorem sAt19From1560 : every (fun i => sAt19 (1560+i)) 520 = true := by decide +kernel
private theorem sAt19From2080 : every (fun i => sAt19 (2080+i)) 520 = true := by decide +kernel
private theorem sAt19From2600 : every (fun i => sAt19 (2600+i)) 520 = true := by decide +kernel
private theorem sAt19From3120 : every (fun i => sAt19 (3120+i)) 520 = true := by decide +kernel
private theorem sAt19From3640 : every (fun i => sAt19 (3640+i)) 520 = true := by decide +kernel
private theorem sAt19From4160 : every (fun i => sAt19 (4160+i)) 520 = true := by decide +kernel
private theorem sAt19From4680 : every (fun i => sAt19 (4680+i)) 520 = true := by decide +kernel
private theorem sAt19From5200 : every (fun i => sAt19 (5200+i)) 520 = true := by decide +kernel
private theorem sAt19From5720 : every (fun i => sAt19 (5720+i)) 520 = true := by decide +kernel
private theorem sAt19From6240 : every (fun i => sAt19 (6240+i)) 520 = true := by decide +kernel
private theorem sAt19From6760 : every (fun i => sAt19 (6760+i)) 377 = true := by decide +kernel
theorem o19 : test 13 13 B13 B13 R J 19 := by
  unfold test entry gate
  apply (Bool.and_eq_true _ _).mpr
  refine ⟨(Bool.and_eq_true _ _).mpr ⟨?_, (@stitch sAt19 6760 377 (@stitch sAt19 6240 520 (@stitch sAt19 5720 520 (@stitch sAt19 5200 520 (@stitch sAt19 4680 520 (@stitch sAt19 4160 520 (@stitch sAt19 3640 520 (@stitch sAt19 3120 520 (@stitch sAt19 2600 520 (@stitch sAt19 2080 520 (@stitch sAt19 1560 520 (@stitch sAt19 1040 520 (@stitch sAt19 520 520 (@stitch sAt19 0 520 (show every sAt19 0 = true from rfl) sAt19From0) sAt19From520) sAt19From1040) sAt19From1560) sAt19From2080) sAt19From2600) sAt19From3120) sAt19From3640) sAt19From4160) sAt19From4680) sAt19From5200) sAt19From5720) sAt19From6240) sAt19From6760)⟩,(@stitch mAt19 1600 98 (@stitch mAt19 1280 320 (@stitch mAt19 960 320 (@stitch mAt19 640 320 (@stitch mAt19 320 320 (@stitch mAt19 0 320 (show every mAt19 0 = true from rfl) mAt19From0) mAt19From320) mAt19From640) mAt19From960) mAt19From1280) mAt19From1600)⟩
  decide +kernel
end Interval.Rotor.Weft.V1313
