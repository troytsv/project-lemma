import WeftV1616Data
namespace Interval.Rotor.Weft.V1616
open Verify
set_option maxHeartbeats 0
set_option maxRecDepth 500000
private def mAt8 := maincheck coord 16 16 (spot 9 5) (B16 9) (B16 9) (R 9 5) (R 8 5) (J 9 5)
private theorem mAt8From0 : every (fun i => mAt8 (0+i)) 320 = true := by decide +kernel
private theorem mAt8From320 : every (fun i => mAt8 (320+i)) 320 = true := by decide +kernel
private theorem mAt8From640 : every (fun i => mAt8 (640+i)) 320 = true := by decide +kernel
private theorem mAt8From960 : every (fun i => mAt8 (960+i)) 12 = true := by decide +kernel
private def sAt8 := subcheck coord 16 16 (spot 9 5) (B16 9) (B16 9) (R 9 5) (R 8 5) (J 9 5)
private theorem sAt8From0 : every (fun i => sAt8 (0+i)) 520 = true := by decide +kernel
private theorem sAt8From520 : every (fun i => sAt8 (520+i)) 520 = true := by decide +kernel
private theorem sAt8From1040 : every (fun i => sAt8 (1040+i)) 520 = true := by decide +kernel
private theorem sAt8From1560 : every (fun i => sAt8 (1560+i)) 520 = true := by decide +kernel
private theorem sAt8From2080 : every (fun i => sAt8 (2080+i)) 520 = true := by decide +kernel
private theorem sAt8From2600 : every (fun i => sAt8 (2600+i)) 520 = true := by decide +kernel
private theorem sAt8From3120 : every (fun i => sAt8 (3120+i)) 383 = true := by decide +kernel
theorem o8 : test 16 16 B16 B16 R J 8 := by
  unfold test entry gate
  apply (Bool.and_eq_true _ _).mpr
  refine ⟨(Bool.and_eq_true _ _).mpr ⟨?_, (@stitch sAt8 3120 383 (@stitch sAt8 2600 520 (@stitch sAt8 2080 520 (@stitch sAt8 1560 520 (@stitch sAt8 1040 520 (@stitch sAt8 520 520 (@stitch sAt8 0 520 (show every sAt8 0 = true from rfl) sAt8From0) sAt8From520) sAt8From1040) sAt8From1560) sAt8From2080) sAt8From2600) sAt8From3120)⟩,(@stitch mAt8 960 12 (@stitch mAt8 640 320 (@stitch mAt8 320 320 (@stitch mAt8 0 320 (show every mAt8 0 = true from rfl) mAt8From0) mAt8From320) mAt8From640) mAt8From960)⟩
  decide +kernel
end Interval.Rotor.Weft.V1616
