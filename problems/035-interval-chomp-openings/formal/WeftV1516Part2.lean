import WeftV1516Data
namespace Interval.Rotor.Weft.V1516
open Verify
set_option maxHeartbeats 0
set_option maxRecDepth 500000
private def mAt3 := maincheck coord 15 16 (spot 4 5) (B15 4) (B15 4) (R 4 5) (R 3 5) (J 4 5)
private theorem mAt3From0 : every (fun i => mAt3 (0+i)) 320 = true := by decide +kernel
private theorem mAt3From320 : every (fun i => mAt3 (320+i)) 260 = true := by decide +kernel
private def sAt3 := subcheck coord 15 16 (spot 4 5) (B15 4) (B15 4) (R 4 5) (R 3 5) (J 4 5)
private theorem sAt3From0 : every (fun i => sAt3 (0+i)) 520 = true := by decide +kernel
private theorem sAt3From520 : every (fun i => sAt3 (520+i)) 520 = true := by decide +kernel
private theorem sAt3From1040 : every (fun i => sAt3 (1040+i)) 520 = true := by decide +kernel
private theorem sAt3From1560 : every (fun i => sAt3 (1560+i)) 520 = true := by decide +kernel
private theorem sAt3From2080 : every (fun i => sAt3 (2080+i)) 520 = true := by decide +kernel
private theorem sAt3From2600 : every (fun i => sAt3 (2600+i)) 520 = true := by decide +kernel
private theorem sAt3From3120 : every (fun i => sAt3 (3120+i)) 520 = true := by decide +kernel
private theorem sAt3From3640 : every (fun i => sAt3 (3640+i)) 520 = true := by decide +kernel
private theorem sAt3From4160 : every (fun i => sAt3 (4160+i)) 520 = true := by decide +kernel
private theorem sAt3From4680 : every (fun i => sAt3 (4680+i)) 520 = true := by decide +kernel
private theorem sAt3From5200 : every (fun i => sAt3 (5200+i)) 236 = true := by decide +kernel
theorem o3 : test 15 16 B15 B15 R J 3 := by
  unfold test entry gate
  apply (Bool.and_eq_true _ _).mpr
  refine ⟨(Bool.and_eq_true _ _).mpr ⟨?_, (@stitch sAt3 5200 236 (@stitch sAt3 4680 520 (@stitch sAt3 4160 520 (@stitch sAt3 3640 520 (@stitch sAt3 3120 520 (@stitch sAt3 2600 520 (@stitch sAt3 2080 520 (@stitch sAt3 1560 520 (@stitch sAt3 1040 520 (@stitch sAt3 520 520 (@stitch sAt3 0 520 (show every sAt3 0 = true from rfl) sAt3From0) sAt3From520) sAt3From1040) sAt3From1560) sAt3From2080) sAt3From2600) sAt3From3120) sAt3From3640) sAt3From4160) sAt3From4680) sAt3From5200)⟩,(@stitch mAt3 320 260 (@stitch mAt3 0 320 (show every mAt3 0 = true from rfl) mAt3From0) mAt3From320)⟩
  decide +kernel
end Interval.Rotor.Weft.V1516
