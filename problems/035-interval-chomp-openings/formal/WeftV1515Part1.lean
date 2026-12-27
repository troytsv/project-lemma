import WeftV1515Data
namespace Interval.Rotor.Weft.V1515
open Verify
set_option maxHeartbeats 0
set_option maxRecDepth 500000
theorem o0 : test 15 15 B15 B15 R J 0 := by
  unfold test entry; decide +kernel
theorem o1 : test 15 15 B15 B15 R J 1 := by
  unfold test entry; decide +kernel
private def mAt2 := maincheck coord 15 15 (spot 3 5) (B15 3) (B15 3) (R 3 5) (R 2 5) (J 3 5)
private theorem mAt2From0 : every (fun i => mAt2 (0+i)) 320 = true := by decide +kernel
private theorem mAt2From320 : every (fun i => mAt2 (320+i)) 320 = true := by decide +kernel
private theorem mAt2From640 : every (fun i => mAt2 (640+i)) 192 = true := by decide +kernel
private def sAt2 := subcheck coord 15 15 (spot 3 5) (B15 3) (B15 3) (R 3 5) (R 2 5) (J 3 5)
private theorem sAt2From0 : every (fun i => sAt2 (0+i)) 520 = true := by decide +kernel
private theorem sAt2From520 : every (fun i => sAt2 (520+i)) 520 = true := by decide +kernel
private theorem sAt2From1040 : every (fun i => sAt2 (1040+i)) 520 = true := by decide +kernel
private theorem sAt2From1560 : every (fun i => sAt2 (1560+i)) 520 = true := by decide +kernel
private theorem sAt2From2080 : every (fun i => sAt2 (2080+i)) 191 = true := by decide +kernel
theorem o2 : test 15 15 B15 B15 R J 2 := by
  unfold test entry gate
  apply (Bool.and_eq_true _ _).mpr
  refine ⟨(Bool.and_eq_true _ _).mpr ⟨?_, (@stitch sAt2 2080 191 (@stitch sAt2 1560 520 (@stitch sAt2 1040 520 (@stitch sAt2 520 520 (@stitch sAt2 0 520 (show every sAt2 0 = true from rfl) sAt2From0) sAt2From520) sAt2From1040) sAt2From1560) sAt2From2080)⟩,(@stitch mAt2 640 192 (@stitch mAt2 320 320 (@stitch mAt2 0 320 (show every mAt2 0 = true from rfl) mAt2From0) mAt2From320) mAt2From640)⟩
  decide +kernel
end Interval.Rotor.Weft.V1515
