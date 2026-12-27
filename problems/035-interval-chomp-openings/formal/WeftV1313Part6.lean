import WeftV1313Data
namespace Interval.Rotor.Weft.V1313
open Verify
set_option maxHeartbeats 0
set_option maxRecDepth 500000
private def mAt14 := maincheck coord 13 13 (spot 15 5) (B13 15) (B13 15) (R 15 5) (R 14 5) (J 15 5)
private theorem mAt14From0 : every (fun i => mAt14 (0+i)) 320 = true := by decide +kernel
private theorem mAt14From320 : every (fun i => mAt14 (320+i)) 320 = true := by decide +kernel
private theorem mAt14From640 : every (fun i => mAt14 (640+i)) 309 = true := by decide +kernel
private def sAt14 := subcheck coord 13 13 (spot 15 5) (B13 15) (B13 15) (R 15 5) (R 14 5) (J 15 5)
private theorem sAt14From0 : every (fun i => sAt14 (0+i)) 520 = true := by decide +kernel
private theorem sAt14From520 : every (fun i => sAt14 (520+i)) 520 = true := by decide +kernel
private theorem sAt14From1040 : every (fun i => sAt14 (1040+i)) 520 = true := by decide +kernel
private theorem sAt14From1560 : every (fun i => sAt14 (1560+i)) 520 = true := by decide +kernel
private theorem sAt14From2080 : every (fun i => sAt14 (2080+i)) 520 = true := by decide +kernel
private theorem sAt14From2600 : every (fun i => sAt14 (2600+i)) 520 = true := by decide +kernel
private theorem sAt14From3120 : every (fun i => sAt14 (3120+i)) 520 = true := by decide +kernel
private theorem sAt14From3640 : every (fun i => sAt14 (3640+i)) 20 = true := by decide +kernel
theorem o14 : test 13 13 B13 B13 R J 14 := by
  unfold test entry gate
  apply (Bool.and_eq_true _ _).mpr
  refine ⟨(Bool.and_eq_true _ _).mpr ⟨?_, (@stitch sAt14 3640 20 (@stitch sAt14 3120 520 (@stitch sAt14 2600 520 (@stitch sAt14 2080 520 (@stitch sAt14 1560 520 (@stitch sAt14 1040 520 (@stitch sAt14 520 520 (@stitch sAt14 0 520 (show every sAt14 0 = true from rfl) sAt14From0) sAt14From520) sAt14From1040) sAt14From1560) sAt14From2080) sAt14From2600) sAt14From3120) sAt14From3640)⟩,(@stitch mAt14 640 309 (@stitch mAt14 320 320 (@stitch mAt14 0 320 (show every mAt14 0 = true from rfl) mAt14From0) mAt14From320) mAt14From640)⟩
  decide +kernel
end Interval.Rotor.Weft.V1313
