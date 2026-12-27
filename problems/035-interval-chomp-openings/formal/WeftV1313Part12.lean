import WeftV1313Data
namespace Interval.Rotor.Weft.V1313
open Verify
set_option maxHeartbeats 0
set_option maxRecDepth 500000
private def mAt20 := maincheck coord 13 13 (spot 21 5) (B13 21) (B13 21) (R 21 5) (R 20 5) (J 21 5)
private theorem mAt20From0 : every (fun i => mAt20 (0+i)) 320 = true := by decide +kernel
private theorem mAt20From320 : every (fun i => mAt20 (320+i)) 320 = true := by decide +kernel
private theorem mAt20From640 : every (fun i => mAt20 (640+i)) 320 = true := by decide +kernel
private theorem mAt20From960 : every (fun i => mAt20 (960+i)) 320 = true := by decide +kernel
private theorem mAt20From1280 : every (fun i => mAt20 (1280+i)) 320 = true := by decide +kernel
private theorem mAt20From1600 : every (fun i => mAt20 (1600+i)) 320 = true := by decide +kernel
private theorem mAt20From1920 : every (fun i => mAt20 (1920+i)) 231 = true := by decide +kernel
private def sAt20 := subcheck coord 13 13 (spot 21 5) (B13 21) (B13 21) (R 21 5) (R 20 5) (J 21 5)
private theorem sAt20From0 : every (fun i => sAt20 (0+i)) 520 = true := by decide +kernel
private theorem sAt20From520 : every (fun i => sAt20 (520+i)) 520 = true := by decide +kernel
private theorem sAt20From1040 : every (fun i => sAt20 (1040+i)) 520 = true := by decide +kernel
private theorem sAt20From1560 : every (fun i => sAt20 (1560+i)) 520 = true := by decide +kernel
private theorem sAt20From2080 : every (fun i => sAt20 (2080+i)) 520 = true := by decide +kernel
private theorem sAt20From2600 : every (fun i => sAt20 (2600+i)) 520 = true := by decide +kernel
private theorem sAt20From3120 : every (fun i => sAt20 (3120+i)) 520 = true := by decide +kernel
private theorem sAt20From3640 : every (fun i => sAt20 (3640+i)) 520 = true := by decide +kernel
private theorem sAt20From4160 : every (fun i => sAt20 (4160+i)) 520 = true := by decide +kernel
private theorem sAt20From4680 : every (fun i => sAt20 (4680+i)) 520 = true := by decide +kernel
private theorem sAt20From5200 : every (fun i => sAt20 (5200+i)) 520 = true := by decide +kernel
private theorem sAt20From5720 : every (fun i => sAt20 (5720+i)) 520 = true := by decide +kernel
private theorem sAt20From6240 : every (fun i => sAt20 (6240+i)) 520 = true := by decide +kernel
private theorem sAt20From6760 : every (fun i => sAt20 (6760+i)) 520 = true := by decide +kernel
private theorem sAt20From7280 : every (fun i => sAt20 (7280+i)) 520 = true := by decide +kernel
private theorem sAt20From7800 : every (fun i => sAt20 (7800+i)) 453 = true := by decide +kernel
theorem o20 : test 13 13 B13 B13 R J 20 := by
  unfold test entry gate
  apply (Bool.and_eq_true _ _).mpr
  refine ⟨(Bool.and_eq_true _ _).mpr ⟨?_, (@stitch sAt20 7800 453 (@stitch sAt20 7280 520 (@stitch sAt20 6760 520 (@stitch sAt20 6240 520 (@stitch sAt20 5720 520 (@stitch sAt20 5200 520 (@stitch sAt20 4680 520 (@stitch sAt20 4160 520 (@stitch sAt20 3640 520 (@stitch sAt20 3120 520 (@stitch sAt20 2600 520 (@stitch sAt20 2080 520 (@stitch sAt20 1560 520 (@stitch sAt20 1040 520 (@stitch sAt20 520 520 (@stitch sAt20 0 520 (show every sAt20 0 = true from rfl) sAt20From0) sAt20From520) sAt20From1040) sAt20From1560) sAt20From2080) sAt20From2600) sAt20From3120) sAt20From3640) sAt20From4160) sAt20From4680) sAt20From5200) sAt20From5720) sAt20From6240) sAt20From6760) sAt20From7280) sAt20From7800)⟩,(@stitch mAt20 1920 231 (@stitch mAt20 1600 320 (@stitch mAt20 1280 320 (@stitch mAt20 960 320 (@stitch mAt20 640 320 (@stitch mAt20 320 320 (@stitch mAt20 0 320 (show every mAt20 0 = true from rfl) mAt20From0) mAt20From320) mAt20From640) mAt20From960) mAt20From1280) mAt20From1600) mAt20From1920)⟩
  decide +kernel
end Interval.Rotor.Weft.V1313
