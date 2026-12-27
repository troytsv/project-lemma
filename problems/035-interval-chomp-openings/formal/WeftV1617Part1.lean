import WeftV1617Data
namespace Interval.Rotor.Weft.V1617
open Verify
set_option maxHeartbeats 0
set_option maxRecDepth 500000
theorem o0 : test 16 17 B16 B16 R J 0 := by
  unfold test entry; decide +kernel
theorem o1 : test 16 17 B16 B16 R J 1 := by
  unfold test entry; decide +kernel
theorem o2 : test 16 17 B16 B16 R J 2 := by
  unfold test entry; decide +kernel
private def mAt3 := maincheck coord 16 17 (spot 4 5) (B16 4) (B16 4) (R 4 5) (R 3 5) (J 4 5)
private theorem mAt3From0 : every (fun i => mAt3 (0+i)) 294 = true := by decide +kernel
private def sAt3 := subcheck coord 16 17 (spot 4 5) (B16 4) (B16 4) (R 4 5) (R 3 5) (J 4 5)
private theorem sAt3From0 : every (fun i => sAt3 (0+i)) 520 = true := by decide +kernel
private theorem sAt3From520 : every (fun i => sAt3 (520+i)) 520 = true := by decide +kernel
private theorem sAt3From1040 : every (fun i => sAt3 (1040+i)) 520 = true := by decide +kernel
private theorem sAt3From1560 : every (fun i => sAt3 (1560+i)) 520 = true := by decide +kernel
private theorem sAt3From2080 : every (fun i => sAt3 (2080+i)) 520 = true := by decide +kernel
private theorem sAt3From2600 : every (fun i => sAt3 (2600+i)) 452 = true := by decide +kernel
theorem o3 : test 16 17 B16 B16 R J 3 := by
  unfold test entry gate
  apply (Bool.and_eq_true _ _).mpr
  refine ⟨(Bool.and_eq_true _ _).mpr ⟨?_, (@stitch sAt3 2600 452 (@stitch sAt3 2080 520 (@stitch sAt3 1560 520 (@stitch sAt3 1040 520 (@stitch sAt3 520 520 (@stitch sAt3 0 520 (show every sAt3 0 = true from rfl) sAt3From0) sAt3From520) sAt3From1040) sAt3From1560) sAt3From2080) sAt3From2600)⟩,(@stitch mAt3 0 294 (show every mAt3 0 = true from rfl) mAt3From0)⟩
  decide +kernel
private def mAt4 := maincheck coord 16 17 (spot 5 5) (B16 5) (B16 5) (R 5 5) (R 4 5) (J 5 5)
private theorem mAt4From0 : every (fun i => mAt4 (0+i)) 320 = true := by decide +kernel
private theorem mAt4From320 : every (fun i => mAt4 (320+i)) 181 = true := by decide +kernel
private def sAt4 := subcheck coord 16 17 (spot 5 5) (B16 5) (B16 5) (R 5 5) (R 4 5) (J 5 5)
private theorem sAt4From0 : every (fun i => sAt4 (0+i)) 520 = true := by decide +kernel
private theorem sAt4From520 : every (fun i => sAt4 (520+i)) 520 = true := by decide +kernel
private theorem sAt4From1040 : every (fun i => sAt4 (1040+i)) 520 = true := by decide +kernel
private theorem sAt4From1560 : every (fun i => sAt4 (1560+i)) 520 = true := by decide +kernel
private theorem sAt4From2080 : every (fun i => sAt4 (2080+i)) 520 = true := by decide +kernel
private theorem sAt4From2600 : every (fun i => sAt4 (2600+i)) 520 = true := by decide +kernel
private theorem sAt4From3120 : every (fun i => sAt4 (3120+i)) 520 = true := by decide +kernel
private theorem sAt4From3640 : every (fun i => sAt4 (3640+i)) 118 = true := by decide +kernel
theorem o4 : test 16 17 B16 B16 R J 4 := by
  unfold test entry gate
  apply (Bool.and_eq_true _ _).mpr
  refine ⟨(Bool.and_eq_true _ _).mpr ⟨?_, (@stitch sAt4 3640 118 (@stitch sAt4 3120 520 (@stitch sAt4 2600 520 (@stitch sAt4 2080 520 (@stitch sAt4 1560 520 (@stitch sAt4 1040 520 (@stitch sAt4 520 520 (@stitch sAt4 0 520 (show every sAt4 0 = true from rfl) sAt4From0) sAt4From520) sAt4From1040) sAt4From1560) sAt4From2080) sAt4From2600) sAt4From3120) sAt4From3640)⟩,(@stitch mAt4 320 181 (@stitch mAt4 0 320 (show every mAt4 0 = true from rfl) mAt4From0) mAt4From320)⟩
  decide +kernel
end Interval.Rotor.Weft.V1617
