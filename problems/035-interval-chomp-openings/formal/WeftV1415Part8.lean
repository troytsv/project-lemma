import WeftV1415Data
namespace Interval.Rotor.Weft.V1415
open Verify
set_option maxHeartbeats 0
set_option maxRecDepth 500000
private def mAt20 := maincheck coord 14 15 (spot 21 5) (B14 21) (B14 21) (R 21 5) (R 20 5) (J 21 5)
private theorem mAt20From0 : every (fun i => mAt20 (0+i)) 266 = true := by decide +kernel
private def sAt20 := subcheck coord 14 15 (spot 21 5) (B14 21) (B14 21) (R 21 5) (R 20 5) (J 21 5)
private theorem sAt20From0 : every (fun i => sAt20 (0+i)) 520 = true := by decide +kernel
private theorem sAt20From520 : every (fun i => sAt20 (520+i)) 520 = true := by decide +kernel
private theorem sAt20From1040 : every (fun i => sAt20 (1040+i)) 520 = true := by decide +kernel
private theorem sAt20From1560 : every (fun i => sAt20 (1560+i)) 375 = true := by decide +kernel
theorem o20 : test 14 15 B14 B14 R J 20 := by
  unfold test entry gate
  apply (Bool.and_eq_true _ _).mpr
  refine ⟨(Bool.and_eq_true _ _).mpr ⟨?_, (@stitch sAt20 1560 375 (@stitch sAt20 1040 520 (@stitch sAt20 520 520 (@stitch sAt20 0 520 (show every sAt20 0 = true from rfl) sAt20From0) sAt20From520) sAt20From1040) sAt20From1560)⟩,(@stitch mAt20 0 266 (show every mAt20 0 = true from rfl) mAt20From0)⟩
  decide +kernel
theorem o21 : test 14 15 B14 B14 R J 21 := by
  unfold test entry; decide +kernel
theorem o22 : test 14 15 B14 B14 R J 22 := by
  unfold test entry; decide +kernel
theorem o23 : test 14 15 B14 B14 R J 23 := by
  unfold test entry; decide +kernel
theorem o24 : test 14 15 B14 B14 R J 24 := by
  unfold test entry; decide +kernel
end Interval.Rotor.Weft.V1415
