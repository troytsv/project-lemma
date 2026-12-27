import WeftV1516Data
namespace Interval.Rotor.Weft.V1516
open Verify
set_option maxHeartbeats 0
set_option maxRecDepth 500000
private def mAt4 := maincheck coord 15 16 (spot 5 5) (B15 5) (B15 5) (R 5 5) (R 4 5) (J 5 5)
private theorem mAt4From0 : every (fun i => mAt4 (0+i)) 320 = true := by decide +kernel
private theorem mAt4From320 : every (fun i => mAt4 (320+i)) 320 = true := by decide +kernel
private theorem mAt4From640 : every (fun i => mAt4 (640+i)) 116 = true := by decide +kernel
private def sAt4 := subcheck coord 15 16 (spot 5 5) (B15 5) (B15 5) (R 5 5) (R 4 5) (J 5 5)
private theorem sAt4From0 : every (fun i => sAt4 (0+i)) 520 = true := by decide +kernel
private theorem sAt4From520 : every (fun i => sAt4 (520+i)) 520 = true := by decide +kernel
private theorem sAt4From1040 : every (fun i => sAt4 (1040+i)) 520 = true := by decide +kernel
private theorem sAt4From1560 : every (fun i => sAt4 (1560+i)) 520 = true := by decide +kernel
private theorem sAt4From2080 : every (fun i => sAt4 (2080+i)) 520 = true := by decide +kernel
private theorem sAt4From2600 : every (fun i => sAt4 (2600+i)) 520 = true := by decide +kernel
private theorem sAt4From3120 : every (fun i => sAt4 (3120+i)) 520 = true := by decide +kernel
private theorem sAt4From3640 : every (fun i => sAt4 (3640+i)) 520 = true := by decide +kernel
private theorem sAt4From4160 : every (fun i => sAt4 (4160+i)) 520 = true := by decide +kernel
private theorem sAt4From4680 : every (fun i => sAt4 (4680+i)) 520 = true := by decide +kernel
private theorem sAt4From5200 : every (fun i => sAt4 (5200+i)) 520 = true := by decide +kernel
private theorem sAt4From5720 : every (fun i => sAt4 (5720+i)) 175 = true := by decide +kernel
theorem o4 : test 15 16 B15 B15 R J 4 := by
  unfold test entry gate
  apply (Bool.and_eq_true _ _).mpr
  refine ⟨(Bool.and_eq_true _ _).mpr ⟨?_, (@stitch sAt4 5720 175 (@stitch sAt4 5200 520 (@stitch sAt4 4680 520 (@stitch sAt4 4160 520 (@stitch sAt4 3640 520 (@stitch sAt4 3120 520 (@stitch sAt4 2600 520 (@stitch sAt4 2080 520 (@stitch sAt4 1560 520 (@stitch sAt4 1040 520 (@stitch sAt4 520 520 (@stitch sAt4 0 520 (show every sAt4 0 = true from rfl) sAt4From0) sAt4From520) sAt4From1040) sAt4From1560) sAt4From2080) sAt4From2600) sAt4From3120) sAt4From3640) sAt4From4160) sAt4From4680) sAt4From5200) sAt4From5720)⟩,(@stitch mAt4 640 116 (@stitch mAt4 320 320 (@stitch mAt4 0 320 (show every mAt4 0 = true from rfl) mAt4From0) mAt4From320) mAt4From640)⟩
  decide +kernel
end Interval.Rotor.Weft.V1516
