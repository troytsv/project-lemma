import WeftV1313Data
namespace Interval.Rotor.Weft.V1313
open Verify
set_option maxHeartbeats 0
set_option maxRecDepth 500000
private def mAt16 := maincheck coord 13 13 (spot 17 5) (B13 17) (B13 17) (R 17 5) (R 16 5) (J 17 5)
private theorem mAt16From0 : every (fun i => mAt16 (0+i)) 320 = true := by decide +kernel
private theorem mAt16From320 : every (fun i => mAt16 (320+i)) 320 = true := by decide +kernel
private theorem mAt16From640 : every (fun i => mAt16 (640+i)) 320 = true := by decide +kernel
private theorem mAt16From960 : every (fun i => mAt16 (960+i)) 320 = true := by decide +kernel
private theorem mAt16From1280 : every (fun i => mAt16 (1280+i)) 320 = true := by decide +kernel
private theorem mAt16From1600 : every (fun i => mAt16 (1600+i)) 3 = true := by decide +kernel
private def sAt16 := subcheck coord 13 13 (spot 17 5) (B13 17) (B13 17) (R 17 5) (R 16 5) (J 17 5)
private theorem sAt16From0 : every (fun i => sAt16 (0+i)) 520 = true := by decide +kernel
private theorem sAt16From520 : every (fun i => sAt16 (520+i)) 520 = true := by decide +kernel
private theorem sAt16From1040 : every (fun i => sAt16 (1040+i)) 520 = true := by decide +kernel
private theorem sAt16From1560 : every (fun i => sAt16 (1560+i)) 520 = true := by decide +kernel
private theorem sAt16From2080 : every (fun i => sAt16 (2080+i)) 520 = true := by decide +kernel
private theorem sAt16From2600 : every (fun i => sAt16 (2600+i)) 520 = true := by decide +kernel
private theorem sAt16From3120 : every (fun i => sAt16 (3120+i)) 520 = true := by decide +kernel
private theorem sAt16From3640 : every (fun i => sAt16 (3640+i)) 520 = true := by decide +kernel
private theorem sAt16From4160 : every (fun i => sAt16 (4160+i)) 520 = true := by decide +kernel
private theorem sAt16From4680 : every (fun i => sAt16 (4680+i)) 501 = true := by decide +kernel
theorem o16 : test 13 13 B13 B13 R J 16 := by
  unfold test entry gate
  apply (Bool.and_eq_true _ _).mpr
  refine ⟨(Bool.and_eq_true _ _).mpr ⟨?_, (@stitch sAt16 4680 501 (@stitch sAt16 4160 520 (@stitch sAt16 3640 520 (@stitch sAt16 3120 520 (@stitch sAt16 2600 520 (@stitch sAt16 2080 520 (@stitch sAt16 1560 520 (@stitch sAt16 1040 520 (@stitch sAt16 520 520 (@stitch sAt16 0 520 (show every sAt16 0 = true from rfl) sAt16From0) sAt16From520) sAt16From1040) sAt16From1560) sAt16From2080) sAt16From2600) sAt16From3120) sAt16From3640) sAt16From4160) sAt16From4680)⟩,(@stitch mAt16 1600 3 (@stitch mAt16 1280 320 (@stitch mAt16 960 320 (@stitch mAt16 640 320 (@stitch mAt16 320 320 (@stitch mAt16 0 320 (show every mAt16 0 = true from rfl) mAt16From0) mAt16From320) mAt16From640) mAt16From960) mAt16From1280) mAt16From1600)⟩
  decide +kernel
end Interval.Rotor.Weft.V1313
