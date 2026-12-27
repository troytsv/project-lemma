import WeftV1212Data
namespace Interval.Rotor.Weft.V1212
open Verify
set_option maxHeartbeats 0
set_option maxRecDepth 500000
private def mAt12 := maincheck coord 12 12 (spot 13 5) (B12 13) (B12 13) (R 13 5) (R 12 5) (J 13 5)
private theorem mAt12From0 : every (fun i => mAt12 (0+i)) 320 = true := by decide +kernel
private theorem mAt12From320 : every (fun i => mAt12 (320+i)) 320 = true := by decide +kernel
private theorem mAt12From640 : every (fun i => mAt12 (640+i)) 19 = true := by decide +kernel
private def sAt12 := subcheck coord 12 12 (spot 13 5) (B12 13) (B12 13) (R 13 5) (R 12 5) (J 13 5)
private theorem sAt12From0 : every (fun i => sAt12 (0+i)) 520 = true := by decide +kernel
private theorem sAt12From520 : every (fun i => sAt12 (520+i)) 520 = true := by decide +kernel
private theorem sAt12From1040 : every (fun i => sAt12 (1040+i)) 520 = true := by decide +kernel
private theorem sAt12From1560 : every (fun i => sAt12 (1560+i)) 37 = true := by decide +kernel
theorem o12 : test 12 12 B12 B12 R J 12 := by
  unfold test entry gate
  apply (Bool.and_eq_true _ _).mpr
  refine ⟨(Bool.and_eq_true _ _).mpr ⟨?_, (@stitch sAt12 1560 37 (@stitch sAt12 1040 520 (@stitch sAt12 520 520 (@stitch sAt12 0 520 (show every sAt12 0 = true from rfl) sAt12From0) sAt12From520) sAt12From1040) sAt12From1560)⟩,(@stitch mAt12 640 19 (@stitch mAt12 320 320 (@stitch mAt12 0 320 (show every mAt12 0 = true from rfl) mAt12From0) mAt12From320) mAt12From640)⟩
  decide +kernel
private def mAt13 := maincheck coord 12 12 (spot 14 5) (B12 14) (B12 14) (R 14 5) (R 13 5) (J 14 5)
private theorem mAt13From0 : every (fun i => mAt13 (0+i)) 320 = true := by decide +kernel
private theorem mAt13From320 : every (fun i => mAt13 (320+i)) 320 = true := by decide +kernel
private theorem mAt13From640 : every (fun i => mAt13 (640+i)) 77 = true := by decide +kernel
private def sAt13 := subcheck coord 12 12 (spot 14 5) (B12 14) (B12 14) (R 14 5) (R 13 5) (J 14 5)
private theorem sAt13From0 : every (fun i => sAt13 (0+i)) 520 = true := by decide +kernel
private theorem sAt13From520 : every (fun i => sAt13 (520+i)) 520 = true := by decide +kernel
private theorem sAt13From1040 : every (fun i => sAt13 (1040+i)) 322 = true := by decide +kernel
theorem o13 : test 12 12 B12 B12 R J 13 := by
  unfold test entry gate
  apply (Bool.and_eq_true _ _).mpr
  refine ⟨(Bool.and_eq_true _ _).mpr ⟨?_, (@stitch sAt13 1040 322 (@stitch sAt13 520 520 (@stitch sAt13 0 520 (show every sAt13 0 = true from rfl) sAt13From0) sAt13From520) sAt13From1040)⟩,(@stitch mAt13 640 77 (@stitch mAt13 320 320 (@stitch mAt13 0 320 (show every mAt13 0 = true from rfl) mAt13From0) mAt13From320) mAt13From640)⟩
  decide +kernel
private def mAt14 := maincheck coord 12 12 (spot 15 5) (B12 15) (B12 15) (R 15 5) (R 14 5) (J 15 5)
private theorem mAt14From0 : every (fun i => mAt14 (0+i)) 320 = true := by decide +kernel
private theorem mAt14From320 : every (fun i => mAt14 (320+i)) 263 = true := by decide +kernel
private def sAt14 := subcheck coord 12 12 (spot 15 5) (B12 15) (B12 15) (R 15 5) (R 14 5) (J 15 5)
private theorem sAt14From0 : every (fun i => sAt14 (0+i)) 520 = true := by decide +kernel
private theorem sAt14From520 : every (fun i => sAt14 (520+i)) 520 = true := by decide +kernel
private theorem sAt14From1040 : every (fun i => sAt14 (1040+i)) 176 = true := by decide +kernel
theorem o14 : test 12 12 B12 B12 R J 14 := by
  unfold test entry gate
  apply (Bool.and_eq_true _ _).mpr
  refine ⟨(Bool.and_eq_true _ _).mpr ⟨?_, (@stitch sAt14 1040 176 (@stitch sAt14 520 520 (@stitch sAt14 0 520 (show every sAt14 0 = true from rfl) sAt14From0) sAt14From520) sAt14From1040)⟩,(@stitch mAt14 320 263 (@stitch mAt14 0 320 (show every mAt14 0 = true from rfl) mAt14From0) mAt14From320)⟩
  decide +kernel
private def mAt15 := maincheck coord 12 12 (spot 16 5) (B12 16) (B12 16) (R 16 5) (R 15 5) (J 16 5)
private theorem mAt15From0 : every (fun i => mAt15 (0+i)) 320 = true := by decide +kernel
private theorem mAt15From320 : every (fun i => mAt15 (320+i)) 226 = true := by decide +kernel
private def sAt15 := subcheck coord 12 12 (spot 16 5) (B12 16) (B12 16) (R 16 5) (R 15 5) (J 16 5)
private theorem sAt15From0 : every (fun i => sAt15 (0+i)) 520 = true := by decide +kernel
private theorem sAt15From520 : every (fun i => sAt15 (520+i)) 520 = true := by decide +kernel
private theorem sAt15From1040 : every (fun i => sAt15 (1040+i)) 76 = true := by decide +kernel
theorem o15 : test 12 12 B12 B12 R J 15 := by
  unfold test entry gate
  apply (Bool.and_eq_true _ _).mpr
  refine ⟨(Bool.and_eq_true _ _).mpr ⟨?_, (@stitch sAt15 1040 76 (@stitch sAt15 520 520 (@stitch sAt15 0 520 (show every sAt15 0 = true from rfl) sAt15From0) sAt15From520) sAt15From1040)⟩,(@stitch mAt15 320 226 (@stitch mAt15 0 320 (show every mAt15 0 = true from rfl) mAt15From0) mAt15From320)⟩
  decide +kernel
end Interval.Rotor.Weft.V1212
