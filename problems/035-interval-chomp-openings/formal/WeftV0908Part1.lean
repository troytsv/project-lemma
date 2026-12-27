import WeftV0908Data
namespace Interval.Rotor.Weft.V0908
open Verify
set_option maxHeartbeats 0
set_option maxRecDepth 500000
theorem o0 : test 9 8 B09 B08 R J 0 := by
  unfold test entry; decide +kernel
theorem o1 : test 9 8 B09 B08 R J 1 := by
  unfold test entry; decide +kernel
theorem o2 : test 9 8 B09 B08 R J 2 := by
  unfold test entry; decide +kernel
theorem o3 : test 9 8 B09 B08 R J 3 := by
  unfold test entry; decide +kernel
theorem o4 : test 9 8 B09 B08 R J 4 := by
  unfold test entry; decide +kernel
theorem o5 : test 9 8 B09 B08 R J 5 := by
  unfold test entry; decide +kernel
theorem o6 : test 9 8 B09 B08 R J 6 := by
  unfold test entry; decide +kernel
theorem o7 : test 9 8 B09 B08 R J 7 := by
  unfold test entry; decide +kernel
theorem o8 : test 9 8 B09 B08 R J 8 := by
  unfold test entry; decide +kernel
private def mAt9 := maincheck coord 9 8 (spot 10 5) (B09 10) (B08 10) (R 10 5) (R 9 5) (J 10 5)
private theorem mAt9From0 : every (fun i => mAt9 (0+i)) 320 = true := by decide +kernel
private theorem mAt9From320 : every (fun i => mAt9 (320+i)) 284 = true := by decide +kernel
private def sAt9 := subcheck coord 9 8 (spot 10 5) (B09 10) (B08 10) (R 10 5) (R 9 5) (J 10 5)
private theorem sAt9From0 : every (fun i => sAt9 (0+i)) 520 = true := by decide +kernel
private theorem sAt9From520 : every (fun i => sAt9 (520+i)) 520 = true := by decide +kernel
private theorem sAt9From1040 : every (fun i => sAt9 (1040+i)) 323 = true := by decide +kernel
theorem o9 : test 9 8 B09 B08 R J 9 := by
  unfold test entry gate
  apply (Bool.and_eq_true _ _).mpr
  refine ⟨(Bool.and_eq_true _ _).mpr ⟨?_, (@stitch sAt9 1040 323 (@stitch sAt9 520 520 (@stitch sAt9 0 520 (show every sAt9 0 = true from rfl) sAt9From0) sAt9From520) sAt9From1040)⟩,(@stitch mAt9 320 284 (@stitch mAt9 0 320 (show every mAt9 0 = true from rfl) mAt9From0) mAt9From320)⟩
  decide +kernel
end Interval.Rotor.Weft.V0908
