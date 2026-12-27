import WeftV1616Data
namespace Interval.Rotor.Weft.V1616
open Verify
set_option maxHeartbeats 0
set_option maxRecDepth 500000
private def mAt4 := maincheck coord 16 16 (spot 5 5) (B16 5) (B16 5) (R 5 5) (R 4 5) (J 5 5)
private theorem mAt4From0 : every (fun i => mAt4 (0+i)) 320 = true := by decide +kernel
private theorem mAt4From320 : every (fun i => mAt4 (320+i)) 320 = true := by decide +kernel
private theorem mAt4From640 : every (fun i => mAt4 (640+i)) 284 = true := by decide +kernel
private def sAt4 := subcheck coord 16 16 (spot 5 5) (B16 5) (B16 5) (R 5 5) (R 4 5) (J 5 5)
private theorem sAt4From0 : every (fun i => sAt4 (0+i)) 520 = true := by decide +kernel
private theorem sAt4From520 : every (fun i => sAt4 (520+i)) 520 = true := by decide +kernel
private theorem sAt4From1040 : every (fun i => sAt4 (1040+i)) 520 = true := by decide +kernel
private theorem sAt4From1560 : every (fun i => sAt4 (1560+i)) 520 = true := by decide +kernel
private theorem sAt4From2080 : every (fun i => sAt4 (2080+i)) 520 = true := by decide +kernel
private theorem sAt4From2600 : every (fun i => sAt4 (2600+i)) 520 = true := by decide +kernel
private theorem sAt4From3120 : every (fun i => sAt4 (3120+i)) 511 = true := by decide +kernel
theorem o4 : test 16 16 B16 B16 R J 4 := by
  unfold test entry gate
  apply (Bool.and_eq_true _ _).mpr
  refine ⟨(Bool.and_eq_true _ _).mpr ⟨?_, (@stitch sAt4 3120 511 (@stitch sAt4 2600 520 (@stitch sAt4 2080 520 (@stitch sAt4 1560 520 (@stitch sAt4 1040 520 (@stitch sAt4 520 520 (@stitch sAt4 0 520 (show every sAt4 0 = true from rfl) sAt4From0) sAt4From520) sAt4From1040) sAt4From1560) sAt4From2080) sAt4From2600) sAt4From3120)⟩,(@stitch mAt4 640 284 (@stitch mAt4 320 320 (@stitch mAt4 0 320 (show every mAt4 0 = true from rfl) mAt4From0) mAt4From320) mAt4From640)⟩
  decide +kernel
end Interval.Rotor.Weft.V1616
