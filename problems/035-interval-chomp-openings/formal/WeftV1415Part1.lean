import WeftV1415Data
namespace Interval.Rotor.Weft.V1415
open Verify
set_option maxHeartbeats 0
set_option maxRecDepth 500000
theorem o0 : test 14 15 B14 B14 R J 0 := by
  unfold test entry; decide +kernel
theorem o1 : test 14 15 B14 B14 R J 1 := by
  unfold test entry; decide +kernel
private def mAt2 := maincheck coord 14 15 (spot 3 5) (B14 3) (B14 3) (R 3 5) (R 2 5) (J 3 5)
private theorem mAt2From0 : every (fun i => mAt2 (0+i)) 180 = true := by decide +kernel
private def sAt2 := subcheck coord 14 15 (spot 3 5) (B14 3) (B14 3) (R 3 5) (R 2 5) (J 3 5)
private theorem sAt2From0 : every (fun i => sAt2 (0+i)) 520 = true := by decide +kernel
private theorem sAt2From520 : every (fun i => sAt2 (520+i)) 520 = true := by decide +kernel
private theorem sAt2From1040 : every (fun i => sAt2 (1040+i)) 520 = true := by decide +kernel
private theorem sAt2From1560 : every (fun i => sAt2 (1560+i)) 520 = true := by decide +kernel
private theorem sAt2From2080 : every (fun i => sAt2 (2080+i)) 389 = true := by decide +kernel
theorem o2 : test 14 15 B14 B14 R J 2 := by
  unfold test entry gate
  apply (Bool.and_eq_true _ _).mpr
  refine ⟨(Bool.and_eq_true _ _).mpr ⟨?_, (@stitch sAt2 2080 389 (@stitch sAt2 1560 520 (@stitch sAt2 1040 520 (@stitch sAt2 520 520 (@stitch sAt2 0 520 (show every sAt2 0 = true from rfl) sAt2From0) sAt2From520) sAt2From1040) sAt2From1560) sAt2From2080)⟩,(@stitch mAt2 0 180 (show every mAt2 0 = true from rfl) mAt2From0)⟩
  decide +kernel
private def mAt3 := maincheck coord 14 15 (spot 4 5) (B14 4) (B14 4) (R 4 5) (R 3 5) (J 4 5)
private theorem mAt3From0 : every (fun i => mAt3 (0+i)) 320 = true := by decide +kernel
private theorem mAt3From320 : every (fun i => mAt3 (320+i)) 51 = true := by decide +kernel
private def sAt3 := subcheck coord 14 15 (spot 4 5) (B14 4) (B14 4) (R 4 5) (R 3 5) (J 4 5)
private theorem sAt3From0 : every (fun i => sAt3 (0+i)) 520 = true := by decide +kernel
private theorem sAt3From520 : every (fun i => sAt3 (520+i)) 520 = true := by decide +kernel
private theorem sAt3From1040 : every (fun i => sAt3 (1040+i)) 520 = true := by decide +kernel
private theorem sAt3From1560 : every (fun i => sAt3 (1560+i)) 520 = true := by decide +kernel
private theorem sAt3From2080 : every (fun i => sAt3 (2080+i)) 520 = true := by decide +kernel
private theorem sAt3From2600 : every (fun i => sAt3 (2600+i)) 520 = true := by decide +kernel
private theorem sAt3From3120 : every (fun i => sAt3 (3120+i)) 364 = true := by decide +kernel
theorem o3 : test 14 15 B14 B14 R J 3 := by
  unfold test entry gate
  apply (Bool.and_eq_true _ _).mpr
  refine ⟨(Bool.and_eq_true _ _).mpr ⟨?_, (@stitch sAt3 3120 364 (@stitch sAt3 2600 520 (@stitch sAt3 2080 520 (@stitch sAt3 1560 520 (@stitch sAt3 1040 520 (@stitch sAt3 520 520 (@stitch sAt3 0 520 (show every sAt3 0 = true from rfl) sAt3From0) sAt3From520) sAt3From1040) sAt3From1560) sAt3From2080) sAt3From2600) sAt3From3120)⟩,(@stitch mAt3 320 51 (@stitch mAt3 0 320 (show every mAt3 0 = true from rfl) mAt3From0) mAt3From320)⟩
  decide +kernel
end Interval.Rotor.Weft.V1415
