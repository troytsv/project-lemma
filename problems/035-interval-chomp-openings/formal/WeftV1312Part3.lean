import WeftV1312Data
namespace Interval.Rotor.Weft.V1312
open Verify
set_option maxHeartbeats 0
set_option maxRecDepth 500000
private def mAt11 := maincheck coord 13 12 (spot 12 5) (B13 12) (B12 12) (R 12 5) (R 11 5) (J 12 5)
private theorem mAt11From0 : every (fun i => mAt11 (0+i)) 320 = true := by decide +kernel
private theorem mAt11From320 : every (fun i => mAt11 (320+i)) 320 = true := by decide +kernel
private theorem mAt11From640 : every (fun i => mAt11 (640+i)) 49 = true := by decide +kernel
private def sAt11 := subcheck coord 13 12 (spot 12 5) (B13 12) (B12 12) (R 12 5) (R 11 5) (J 12 5)
private theorem sAt11From0 : every (fun i => sAt11 (0+i)) 520 = true := by decide +kernel
private theorem sAt11From520 : every (fun i => sAt11 (520+i)) 412 = true := by decide +kernel
theorem o11 : test 13 12 B13 B12 R J 11 := by
  unfold test entry gate
  apply (Bool.and_eq_true _ _).mpr
  refine ⟨(Bool.and_eq_true _ _).mpr ⟨?_, (@stitch sAt11 520 412 (@stitch sAt11 0 520 (show every sAt11 0 = true from rfl) sAt11From0) sAt11From520)⟩,(@stitch mAt11 640 49 (@stitch mAt11 320 320 (@stitch mAt11 0 320 (show every mAt11 0 = true from rfl) mAt11From0) mAt11From320) mAt11From640)⟩
  decide +kernel
private def mAt12 := maincheck coord 13 12 (spot 13 5) (B13 13) (B12 13) (R 13 5) (R 12 5) (J 13 5)
private theorem mAt12From0 : every (fun i => mAt12 (0+i)) 320 = true := by decide +kernel
private theorem mAt12From320 : every (fun i => mAt12 (320+i)) 320 = true := by decide +kernel
private theorem mAt12From640 : every (fun i => mAt12 (640+i)) 23 = true := by decide +kernel
private def sAt12 := subcheck coord 13 12 (spot 13 5) (B13 13) (B12 13) (R 13 5) (R 12 5) (J 13 5)
private theorem sAt12From0 : every (fun i => sAt12 (0+i)) 520 = true := by decide +kernel
private theorem sAt12From520 : every (fun i => sAt12 (520+i)) 488 = true := by decide +kernel
theorem o12 : test 13 12 B13 B12 R J 12 := by
  unfold test entry gate
  apply (Bool.and_eq_true _ _).mpr
  refine ⟨(Bool.and_eq_true _ _).mpr ⟨?_, (@stitch sAt12 520 488 (@stitch sAt12 0 520 (show every sAt12 0 = true from rfl) sAt12From0) sAt12From520)⟩,(@stitch mAt12 640 23 (@stitch mAt12 320 320 (@stitch mAt12 0 320 (show every mAt12 0 = true from rfl) mAt12From0) mAt12From320) mAt12From640)⟩
  decide +kernel
private def mAt13 := maincheck coord 13 12 (spot 14 5) (B13 14) (B12 14) (R 14 5) (R 13 5) (J 14 5)
private theorem mAt13From0 : every (fun i => mAt13 (0+i)) 320 = true := by decide +kernel
private theorem mAt13From320 : every (fun i => mAt13 (320+i)) 320 = true := by decide +kernel
private theorem mAt13From640 : every (fun i => mAt13 (640+i)) 211 = true := by decide +kernel
private def sAt13 := subcheck coord 13 12 (spot 14 5) (B13 14) (B12 14) (R 14 5) (R 13 5) (J 14 5)
private theorem sAt13From0 : every (fun i => sAt13 (0+i)) 520 = true := by decide +kernel
private theorem sAt13From520 : every (fun i => sAt13 (520+i)) 347 = true := by decide +kernel
theorem o13 : test 13 12 B13 B12 R J 13 := by
  unfold test entry gate
  apply (Bool.and_eq_true _ _).mpr
  refine ⟨(Bool.and_eq_true _ _).mpr ⟨?_, (@stitch sAt13 520 347 (@stitch sAt13 0 520 (show every sAt13 0 = true from rfl) sAt13From0) sAt13From520)⟩,(@stitch mAt13 640 211 (@stitch mAt13 320 320 (@stitch mAt13 0 320 (show every mAt13 0 = true from rfl) mAt13From0) mAt13From320) mAt13From640)⟩
  decide +kernel
private def mAt14 := maincheck coord 13 12 (spot 15 5) (B13 15) (B12 15) (R 15 5) (R 14 5) (J 15 5)
private theorem mAt14From0 : every (fun i => mAt14 (0+i)) 320 = true := by decide +kernel
private theorem mAt14From320 : every (fun i => mAt14 (320+i)) 320 = true := by decide +kernel
private theorem mAt14From640 : every (fun i => mAt14 (640+i)) 137 = true := by decide +kernel
private def sAt14 := subcheck coord 13 12 (spot 15 5) (B13 15) (B12 15) (R 15 5) (R 14 5) (J 15 5)
private theorem sAt14From0 : every (fun i => sAt14 (0+i)) 520 = true := by decide +kernel
private theorem sAt14From520 : every (fun i => sAt14 (520+i)) 367 = true := by decide +kernel
theorem o14 : test 13 12 B13 B12 R J 14 := by
  unfold test entry gate
  apply (Bool.and_eq_true _ _).mpr
  refine ⟨(Bool.and_eq_true _ _).mpr ⟨?_, (@stitch sAt14 520 367 (@stitch sAt14 0 520 (show every sAt14 0 = true from rfl) sAt14From0) sAt14From520)⟩,(@stitch mAt14 640 137 (@stitch mAt14 320 320 (@stitch mAt14 0 320 (show every mAt14 0 = true from rfl) mAt14From0) mAt14From320) mAt14From640)⟩
  decide +kernel
end Interval.Rotor.Weft.V1312
