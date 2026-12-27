import WeftV1313Data
namespace Interval.Rotor.Weft.V1313
open Verify
set_option maxHeartbeats 0
set_option maxRecDepth 500000
private def mAt18 := maincheck coord 13 13 (spot 19 5) (B13 19) (B13 19) (R 19 5) (R 18 5) (J 19 5)
private theorem mAt18From0 : every (fun i => mAt18 (0+i)) 320 = true := by decide +kernel
private theorem mAt18From320 : every (fun i => mAt18 (320+i)) 320 = true := by decide +kernel
private theorem mAt18From640 : every (fun i => mAt18 (640+i)) 320 = true := by decide +kernel
private theorem mAt18From960 : every (fun i => mAt18 (960+i)) 320 = true := by decide +kernel
private theorem mAt18From1280 : every (fun i => mAt18 (1280+i)) 320 = true := by decide +kernel
private theorem mAt18From1600 : every (fun i => mAt18 (1600+i)) 120 = true := by decide +kernel
private def sAt18 := subcheck coord 13 13 (spot 19 5) (B13 19) (B13 19) (R 19 5) (R 18 5) (J 19 5)
private theorem sAt18From0 : every (fun i => sAt18 (0+i)) 520 = true := by decide +kernel
private theorem sAt18From520 : every (fun i => sAt18 (520+i)) 520 = true := by decide +kernel
private theorem sAt18From1040 : every (fun i => sAt18 (1040+i)) 520 = true := by decide +kernel
private theorem sAt18From1560 : every (fun i => sAt18 (1560+i)) 520 = true := by decide +kernel
private theorem sAt18From2080 : every (fun i => sAt18 (2080+i)) 520 = true := by decide +kernel
private theorem sAt18From2600 : every (fun i => sAt18 (2600+i)) 520 = true := by decide +kernel
private theorem sAt18From3120 : every (fun i => sAt18 (3120+i)) 520 = true := by decide +kernel
private theorem sAt18From3640 : every (fun i => sAt18 (3640+i)) 501 = true := by decide +kernel
theorem o18 : test 13 13 B13 B13 R J 18 := by
  unfold test entry gate
  apply (Bool.and_eq_true _ _).mpr
  refine ⟨(Bool.and_eq_true _ _).mpr ⟨?_, (@stitch sAt18 3640 501 (@stitch sAt18 3120 520 (@stitch sAt18 2600 520 (@stitch sAt18 2080 520 (@stitch sAt18 1560 520 (@stitch sAt18 1040 520 (@stitch sAt18 520 520 (@stitch sAt18 0 520 (show every sAt18 0 = true from rfl) sAt18From0) sAt18From520) sAt18From1040) sAt18From1560) sAt18From2080) sAt18From2600) sAt18From3120) sAt18From3640)⟩,(@stitch mAt18 1600 120 (@stitch mAt18 1280 320 (@stitch mAt18 960 320 (@stitch mAt18 640 320 (@stitch mAt18 320 320 (@stitch mAt18 0 320 (show every mAt18 0 = true from rfl) mAt18From0) mAt18From320) mAt18From640) mAt18From960) mAt18From1280) mAt18From1600)⟩
  decide +kernel
end Interval.Rotor.Weft.V1313
