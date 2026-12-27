import WeftV0908Data
namespace Interval.Rotor.Weft.V0908
open Verify
set_option maxHeartbeats 0
set_option maxRecDepth 500000
private def mAt10 := maincheck coord 9 8 (spot 11 5) (B09 11) (B08 11) (R 11 5) (R 10 5) (J 11 5)
private theorem mAt10From0 : every (fun i => mAt10 (0+i)) 320 = true := by decide +kernel
private theorem mAt10From320 : every (fun i => mAt10 (320+i)) 303 = true := by decide +kernel
private def sAt10 := subcheck coord 9 8 (spot 11 5) (B09 11) (B08 11) (R 11 5) (R 10 5) (J 11 5)
private theorem sAt10From0 : every (fun i => sAt10 (0+i)) 520 = true := by decide +kernel
private theorem sAt10From520 : every (fun i => sAt10 (520+i)) 520 = true := by decide +kernel
private theorem sAt10From1040 : every (fun i => sAt10 (1040+i)) 520 = true := by decide +kernel
private theorem sAt10From1560 : every (fun i => sAt10 (1560+i)) 233 = true := by decide +kernel
theorem o10 : test 9 8 B09 B08 R J 10 := by
  unfold test entry gate
  apply (Bool.and_eq_true _ _).mpr
  refine ⟨(Bool.and_eq_true _ _).mpr ⟨?_, (@stitch sAt10 1560 233 (@stitch sAt10 1040 520 (@stitch sAt10 520 520 (@stitch sAt10 0 520 (show every sAt10 0 = true from rfl) sAt10From0) sAt10From520) sAt10From1040) sAt10From1560)⟩,(@stitch mAt10 320 303 (@stitch mAt10 0 320 (show every mAt10 0 = true from rfl) mAt10From0) mAt10From320)⟩
  decide +kernel
private def mAt11 := maincheck coord 9 8 (spot 12 5) (B09 12) (B08 12) (R 12 5) (R 11 5) (J 12 5)
private theorem mAt11From0 : every (fun i => mAt11 (0+i)) 320 = true := by decide +kernel
private theorem mAt11From320 : every (fun i => mAt11 (320+i)) 147 = true := by decide +kernel
private def sAt11 := subcheck coord 9 8 (spot 12 5) (B09 12) (B08 12) (R 12 5) (R 11 5) (J 12 5)
private theorem sAt11From0 : every (fun i => sAt11 (0+i)) 520 = true := by decide +kernel
private theorem sAt11From520 : every (fun i => sAt11 (520+i)) 520 = true := by decide +kernel
private theorem sAt11From1040 : every (fun i => sAt11 (1040+i)) 520 = true := by decide +kernel
private theorem sAt11From1560 : every (fun i => sAt11 (1560+i)) 261 = true := by decide +kernel
theorem o11 : test 9 8 B09 B08 R J 11 := by
  unfold test entry gate
  apply (Bool.and_eq_true _ _).mpr
  refine ⟨(Bool.and_eq_true _ _).mpr ⟨?_, (@stitch sAt11 1560 261 (@stitch sAt11 1040 520 (@stitch sAt11 520 520 (@stitch sAt11 0 520 (show every sAt11 0 = true from rfl) sAt11From0) sAt11From520) sAt11From1040) sAt11From1560)⟩,(@stitch mAt11 320 147 (@stitch mAt11 0 320 (show every mAt11 0 = true from rfl) mAt11From0) mAt11From320)⟩
  decide +kernel
private def mAt12 := maincheck coord 9 8 (spot 13 5) (B09 13) (B08 13) (R 13 5) (R 12 5) (J 13 5)
private theorem mAt12From0 : every (fun i => mAt12 (0+i)) 320 = true := by decide +kernel
private theorem mAt12From320 : every (fun i => mAt12 (320+i)) 320 = true := by decide +kernel
private theorem mAt12From640 : every (fun i => mAt12 (640+i)) 320 = true := by decide +kernel
private theorem mAt12From960 : every (fun i => mAt12 (960+i)) 320 = true := by decide +kernel
private theorem mAt12From1280 : every (fun i => mAt12 (1280+i)) 4 = true := by decide +kernel
private def sAt12 := subcheck coord 9 8 (spot 13 5) (B09 13) (B08 13) (R 13 5) (R 12 5) (J 13 5)
private theorem sAt12From0 : every (fun i => sAt12 (0+i)) 520 = true := by decide +kernel
private theorem sAt12From520 : every (fun i => sAt12 (520+i)) 520 = true := by decide +kernel
private theorem sAt12From1040 : every (fun i => sAt12 (1040+i)) 490 = true := by decide +kernel
theorem o12 : test 9 8 B09 B08 R J 12 := by
  unfold test entry gate
  apply (Bool.and_eq_true _ _).mpr
  refine ⟨(Bool.and_eq_true _ _).mpr ⟨?_, (@stitch sAt12 1040 490 (@stitch sAt12 520 520 (@stitch sAt12 0 520 (show every sAt12 0 = true from rfl) sAt12From0) sAt12From520) sAt12From1040)⟩,(@stitch mAt12 1280 4 (@stitch mAt12 960 320 (@stitch mAt12 640 320 (@stitch mAt12 320 320 (@stitch mAt12 0 320 (show every mAt12 0 = true from rfl) mAt12From0) mAt12From320) mAt12From640) mAt12From960) mAt12From1280)⟩
  decide +kernel
end Interval.Rotor.Weft.V0908
