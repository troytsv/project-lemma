import WeftV1315Data
namespace Interval.Rotor.Weft.V1315
open Verify
set_option maxHeartbeats 0
set_option maxRecDepth 500000
theorem o18 : test 13 15 B13 B13 R J 18 := by
  unfold test entry; decide +kernel
theorem o19 : test 13 15 B13 B13 R J 19 := by
  unfold test entry; decide +kernel
private def mAt20 := maincheck coord 13 15 (spot 21 5) (B13 21) (B13 21) (R 21 5) (R 20 5) (J 21 5)
private theorem mAt20From0 : every (fun i => mAt20 (0+i)) 320 = true := by decide +kernel
private theorem mAt20From320 : every (fun i => mAt20 (320+i)) 320 = true := by decide +kernel
private theorem mAt20From640 : every (fun i => mAt20 (640+i)) 320 = true := by decide +kernel
private theorem mAt20From960 : every (fun i => mAt20 (960+i)) 320 = true := by decide +kernel
private theorem mAt20From1280 : every (fun i => mAt20 (1280+i)) 51 = true := by decide +kernel
private def sAt20 := subcheck coord 13 15 (spot 21 5) (B13 21) (B13 21) (R 21 5) (R 20 5) (J 21 5)
private theorem sAt20From0 : every (fun i => sAt20 (0+i)) 90 = true := by decide +kernel
theorem o20 : test 13 15 B13 B13 R J 20 := by
  unfold test entry gate
  apply (Bool.and_eq_true _ _).mpr
  refine ⟨(Bool.and_eq_true _ _).mpr ⟨?_, (@stitch sAt20 0 90 (show every sAt20 0 = true from rfl) sAt20From0)⟩,(@stitch mAt20 1280 51 (@stitch mAt20 960 320 (@stitch mAt20 640 320 (@stitch mAt20 320 320 (@stitch mAt20 0 320 (show every mAt20 0 = true from rfl) mAt20From0) mAt20From320) mAt20From640) mAt20From960) mAt20From1280)⟩
  decide +kernel
theorem o21 : test 13 15 B13 B13 R J 21 := by
  unfold test entry; decide +kernel
theorem o22 : test 13 15 B13 B13 R J 22 := by
  unfold test entry; decide +kernel
end Interval.Rotor.Weft.V1315
