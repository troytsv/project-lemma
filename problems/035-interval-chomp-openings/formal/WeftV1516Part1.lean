import WeftV1516Data
namespace Interval.Rotor.Weft.V1516
open Verify
set_option maxHeartbeats 0
set_option maxRecDepth 500000
theorem o0 : test 15 16 B15 B15 R J 0 := by
  unfold test entry; decide +kernel
theorem o1 : test 15 16 B15 B15 R J 1 := by
  unfold test entry; decide +kernel
private def mAt2 := maincheck coord 15 16 (spot 3 5) (B15 3) (B15 3) (R 3 5) (R 2 5) (J 3 5)
private theorem mAt2From0 : every (fun i => mAt2 (0+i)) 211 = true := by decide +kernel
private def sAt2 := subcheck coord 15 16 (spot 3 5) (B15 3) (B15 3) (R 3 5) (R 2 5) (J 3 5)
private theorem sAt2From0 : every (fun i => sAt2 (0+i)) 520 = true := by decide +kernel
private theorem sAt2From520 : every (fun i => sAt2 (520+i)) 520 = true := by decide +kernel
private theorem sAt2From1040 : every (fun i => sAt2 (1040+i)) 520 = true := by decide +kernel
private theorem sAt2From1560 : every (fun i => sAt2 (1560+i)) 520 = true := by decide +kernel
private theorem sAt2From2080 : every (fun i => sAt2 (2080+i)) 520 = true := by decide +kernel
private theorem sAt2From2600 : every (fun i => sAt2 (2600+i)) 520 = true := by decide +kernel
private theorem sAt2From3120 : every (fun i => sAt2 (3120+i)) 328 = true := by decide +kernel
theorem o2 : test 15 16 B15 B15 R J 2 := by
  unfold test entry gate
  apply (Bool.and_eq_true _ _).mpr
  refine ⟨(Bool.and_eq_true _ _).mpr ⟨?_, (@stitch sAt2 3120 328 (@stitch sAt2 2600 520 (@stitch sAt2 2080 520 (@stitch sAt2 1560 520 (@stitch sAt2 1040 520 (@stitch sAt2 520 520 (@stitch sAt2 0 520 (show every sAt2 0 = true from rfl) sAt2From0) sAt2From520) sAt2From1040) sAt2From1560) sAt2From2080) sAt2From2600) sAt2From3120)⟩,(@stitch mAt2 0 211 (show every mAt2 0 = true from rfl) mAt2From0)⟩
  decide +kernel
end Interval.Rotor.Weft.V1516
