import WeftV1516Data
namespace Interval.Rotor.Weft.V1516
open Verify
set_option maxHeartbeats 0
set_option maxRecDepth 500000
private def mAt5 := maincheck coord 15 16 (spot 6 5) (B15 6) (B15 6) (R 6 5) (R 5 5) (J 6 5)
private theorem mAt5From0 : every (fun i => mAt5 (0+i)) 320 = true := by decide +kernel
private theorem mAt5From320 : every (fun i => mAt5 (320+i)) 320 = true := by decide +kernel
private theorem mAt5From640 : every (fun i => mAt5 (640+i)) 107 = true := by decide +kernel
private def sAt5 := subcheck coord 15 16 (spot 6 5) (B15 6) (B15 6) (R 6 5) (R 5 5) (J 6 5)
private theorem sAt5From0 : every (fun i => sAt5 (0+i)) 520 = true := by decide +kernel
private theorem sAt5From520 : every (fun i => sAt5 (520+i)) 520 = true := by decide +kernel
private theorem sAt5From1040 : every (fun i => sAt5 (1040+i)) 520 = true := by decide +kernel
private theorem sAt5From1560 : every (fun i => sAt5 (1560+i)) 520 = true := by decide +kernel
private theorem sAt5From2080 : every (fun i => sAt5 (2080+i)) 520 = true := by decide +kernel
private theorem sAt5From2600 : every (fun i => sAt5 (2600+i)) 520 = true := by decide +kernel
private theorem sAt5From3120 : every (fun i => sAt5 (3120+i)) 520 = true := by decide +kernel
private theorem sAt5From3640 : every (fun i => sAt5 (3640+i)) 520 = true := by decide +kernel
private theorem sAt5From4160 : every (fun i => sAt5 (4160+i)) 520 = true := by decide +kernel
private theorem sAt5From4680 : every (fun i => sAt5 (4680+i)) 283 = true := by decide +kernel
theorem o5 : test 15 16 B15 B15 R J 5 := by
  unfold test entry gate
  apply (Bool.and_eq_true _ _).mpr
  refine ⟨(Bool.and_eq_true _ _).mpr ⟨?_, (@stitch sAt5 4680 283 (@stitch sAt5 4160 520 (@stitch sAt5 3640 520 (@stitch sAt5 3120 520 (@stitch sAt5 2600 520 (@stitch sAt5 2080 520 (@stitch sAt5 1560 520 (@stitch sAt5 1040 520 (@stitch sAt5 520 520 (@stitch sAt5 0 520 (show every sAt5 0 = true from rfl) sAt5From0) sAt5From520) sAt5From1040) sAt5From1560) sAt5From2080) sAt5From2600) sAt5From3120) sAt5From3640) sAt5From4160) sAt5From4680)⟩,(@stitch mAt5 640 107 (@stitch mAt5 320 320 (@stitch mAt5 0 320 (show every mAt5 0 = true from rfl) mAt5From0) mAt5From320) mAt5From640)⟩
  decide +kernel
end Interval.Rotor.Weft.V1516
