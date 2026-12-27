import WeftV1515Data
namespace Interval.Rotor.Weft.V1515
open Verify
set_option maxHeartbeats 0
set_option maxRecDepth 500000
private def mAt20 := maincheck coord 15 15 (spot 21 5) (B15 21) (B15 21) (R 21 5) (R 20 5) (J 21 5)
private theorem mAt20From0 : every (fun i => mAt20 (0+i)) 320 = true := by decide +kernel
private theorem mAt20From320 : every (fun i => mAt20 (320+i)) 251 = true := by decide +kernel
private def sAt20 := subcheck coord 15 15 (spot 21 5) (B15 21) (B15 21) (R 21 5) (R 20 5) (J 21 5)
private theorem sAt20From0 : every (fun i => sAt20 (0+i)) 520 = true := by decide +kernel
private theorem sAt20From520 : every (fun i => sAt20 (520+i)) 520 = true := by decide +kernel
private theorem sAt20From1040 : every (fun i => sAt20 (1040+i)) 391 = true := by decide +kernel
theorem o20 : test 15 15 B15 B15 R J 20 := by
  unfold test entry gate
  apply (Bool.and_eq_true _ _).mpr
  refine ⟨(Bool.and_eq_true _ _).mpr ⟨?_, (@stitch sAt20 1040 391 (@stitch sAt20 520 520 (@stitch sAt20 0 520 (show every sAt20 0 = true from rfl) sAt20From0) sAt20From520) sAt20From1040)⟩,(@stitch mAt20 320 251 (@stitch mAt20 0 320 (show every mAt20 0 = true from rfl) mAt20From0) mAt20From320)⟩
  decide +kernel
theorem o21 : test 15 15 B15 B15 R J 21 := by
  unfold test entry; decide +kernel
theorem o22 : test 15 15 B15 B15 R J 22 := by
  unfold test entry; decide +kernel
theorem o23 : test 15 15 B15 B15 R J 23 := by
  unfold test entry; decide +kernel
end Interval.Rotor.Weft.V1515
