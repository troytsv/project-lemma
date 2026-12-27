import WeftV1616Data
namespace Interval.Rotor.Weft.V1616
open Verify
set_option maxHeartbeats 0
set_option maxRecDepth 500000
private def mAt7 := maincheck coord 16 16 (spot 8 5) (B16 8) (B16 8) (R 8 5) (R 7 5) (J 8 5)
private theorem mAt7From0 : every (fun i => mAt7 (0+i)) 320 = true := by decide +kernel
private theorem mAt7From320 : every (fun i => mAt7 (320+i)) 320 = true := by decide +kernel
private theorem mAt7From640 : every (fun i => mAt7 (640+i)) 320 = true := by decide +kernel
private theorem mAt7From960 : every (fun i => mAt7 (960+i)) 71 = true := by decide +kernel
private def sAt7 := subcheck coord 16 16 (spot 8 5) (B16 8) (B16 8) (R 8 5) (R 7 5) (J 8 5)
private theorem sAt7From0 : every (fun i => sAt7 (0+i)) 520 = true := by decide +kernel
private theorem sAt7From520 : every (fun i => sAt7 (520+i)) 520 = true := by decide +kernel
private theorem sAt7From1040 : every (fun i => sAt7 (1040+i)) 520 = true := by decide +kernel
private theorem sAt7From1560 : every (fun i => sAt7 (1560+i)) 520 = true := by decide +kernel
private theorem sAt7From2080 : every (fun i => sAt7 (2080+i)) 520 = true := by decide +kernel
private theorem sAt7From2600 : every (fun i => sAt7 (2600+i)) 520 = true := by decide +kernel
private theorem sAt7From3120 : every (fun i => sAt7 (3120+i)) 520 = true := by decide +kernel
private theorem sAt7From3640 : every (fun i => sAt7 (3640+i)) 142 = true := by decide +kernel
theorem o7 : test 16 16 B16 B16 R J 7 := by
  unfold test entry gate
  apply (Bool.and_eq_true _ _).mpr
  refine ⟨(Bool.and_eq_true _ _).mpr ⟨?_, (@stitch sAt7 3640 142 (@stitch sAt7 3120 520 (@stitch sAt7 2600 520 (@stitch sAt7 2080 520 (@stitch sAt7 1560 520 (@stitch sAt7 1040 520 (@stitch sAt7 520 520 (@stitch sAt7 0 520 (show every sAt7 0 = true from rfl) sAt7From0) sAt7From520) sAt7From1040) sAt7From1560) sAt7From2080) sAt7From2600) sAt7From3120) sAt7From3640)⟩,(@stitch mAt7 960 71 (@stitch mAt7 640 320 (@stitch mAt7 320 320 (@stitch mAt7 0 320 (show every mAt7 0 = true from rfl) mAt7From0) mAt7From320) mAt7From640) mAt7From960)⟩
  decide +kernel
end Interval.Rotor.Weft.V1616
