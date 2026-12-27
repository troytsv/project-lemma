import WeftV0908Data
namespace Interval.Rotor.Weft.V0908
open Verify
set_option maxHeartbeats 0
set_option maxRecDepth 500000
private def mAt13 := maincheck coord 9 8 (spot 14 5) (B09 14) (B08 14) (R 14 5) (R 13 5) (J 14 5)
private theorem mAt13From0 : every (fun i => mAt13 (0+i)) 320 = true := by decide +kernel
private theorem mAt13From320 : every (fun i => mAt13 (320+i)) 320 = true := by decide +kernel
private theorem mAt13From640 : every (fun i => mAt13 (640+i)) 320 = true := by decide +kernel
private theorem mAt13From960 : every (fun i => mAt13 (960+i)) 52 = true := by decide +kernel
private def sAt13 := subcheck coord 9 8 (spot 14 5) (B09 14) (B08 14) (R 14 5) (R 13 5) (J 14 5)
private theorem sAt13From0 : every (fun i => sAt13 (0+i)) 520 = true := by decide +kernel
private theorem sAt13From520 : every (fun i => sAt13 (520+i)) 441 = true := by decide +kernel
theorem o13 : test 9 8 B09 B08 R J 13 := by
  unfold test entry gate
  apply (Bool.and_eq_true _ _).mpr
  refine ⟨(Bool.and_eq_true _ _).mpr ⟨?_, (@stitch sAt13 520 441 (@stitch sAt13 0 520 (show every sAt13 0 = true from rfl) sAt13From0) sAt13From520)⟩,(@stitch mAt13 960 52 (@stitch mAt13 640 320 (@stitch mAt13 320 320 (@stitch mAt13 0 320 (show every mAt13 0 = true from rfl) mAt13From0) mAt13From320) mAt13From640) mAt13From960)⟩
  decide +kernel
private def mAt14 := maincheck coord 9 8 (spot 15 5) (B09 15) (B08 15) (R 15 5) (R 14 5) (J 15 5)
private theorem mAt14From0 : every (fun i => mAt14 (0+i)) 320 = true := by decide +kernel
private theorem mAt14From320 : every (fun i => mAt14 (320+i)) 320 = true := by decide +kernel
private theorem mAt14From640 : every (fun i => mAt14 (640+i)) 233 = true := by decide +kernel
private def sAt14 := subcheck coord 9 8 (spot 15 5) (B09 15) (B08 15) (R 15 5) (R 14 5) (J 15 5)
private theorem sAt14From0 : every (fun i => sAt14 (0+i)) 473 = true := by decide +kernel
theorem o14 : test 9 8 B09 B08 R J 14 := by
  unfold test entry gate
  apply (Bool.and_eq_true _ _).mpr
  refine ⟨(Bool.and_eq_true _ _).mpr ⟨?_, (@stitch sAt14 0 473 (show every sAt14 0 = true from rfl) sAt14From0)⟩,(@stitch mAt14 640 233 (@stitch mAt14 320 320 (@stitch mAt14 0 320 (show every mAt14 0 = true from rfl) mAt14From0) mAt14From320) mAt14From640)⟩
  decide +kernel
theorem o15 : test 9 8 B09 B08 R J 15 := by
  unfold test entry; decide +kernel
theorem o16 : test 9 8 B09 B08 R J 16 := by
  unfold test entry; decide +kernel
theorem o17 : test 9 8 B09 B08 R J 17 := by
  unfold test entry; decide +kernel
end Interval.Rotor.Weft.V0908
