import WeftV0910Data
namespace Interval.Rotor.Weft.V0910
open Verify
set_option maxHeartbeats 0
set_option maxRecDepth 500000
private def mAt11 := maincheck coord 9 10 (spot 12 5) (B09 12) (B09 12) (R 12 5) (R 11 5) (J 12 5)
private theorem mAt11From0 : every (fun i => mAt11 (0+i)) 320 = true := by decide +kernel
private theorem mAt11From320 : every (fun i => mAt11 (320+i)) 194 = true := by decide +kernel
private def sAt11 := subcheck coord 9 10 (spot 12 5) (B09 12) (B09 12) (R 12 5) (R 11 5) (J 12 5)
private theorem sAt11From0 : every (fun i => sAt11 (0+i)) 520 = true := by decide +kernel
private theorem sAt11From520 : every (fun i => sAt11 (520+i)) 520 = true := by decide +kernel
private theorem sAt11From1040 : every (fun i => sAt11 (1040+i)) 520 = true := by decide +kernel
private theorem sAt11From1560 : every (fun i => sAt11 (1560+i)) 309 = true := by decide +kernel
theorem o11 : test 9 10 B09 B09 R J 11 := by
  unfold test entry gate
  apply (Bool.and_eq_true _ _).mpr
  refine ⟨(Bool.and_eq_true _ _).mpr ⟨?_, (@stitch sAt11 1560 309 (@stitch sAt11 1040 520 (@stitch sAt11 520 520 (@stitch sAt11 0 520 (show every sAt11 0 = true from rfl) sAt11From0) sAt11From520) sAt11From1040) sAt11From1560)⟩,(@stitch mAt11 320 194 (@stitch mAt11 0 320 (show every mAt11 0 = true from rfl) mAt11From0) mAt11From320)⟩
  decide +kernel
private def mAt12 := maincheck coord 9 10 (spot 13 5) (B09 13) (B09 13) (R 13 5) (R 12 5) (J 13 5)
private theorem mAt12From0 : every (fun i => mAt12 (0+i)) 320 = true := by decide +kernel
private theorem mAt12From320 : every (fun i => mAt12 (320+i)) 202 = true := by decide +kernel
private def sAt12 := subcheck coord 9 10 (spot 13 5) (B09 13) (B09 13) (R 13 5) (R 12 5) (J 13 5)
private theorem sAt12From0 : every (fun i => sAt12 (0+i)) 520 = true := by decide +kernel
private theorem sAt12From520 : every (fun i => sAt12 (520+i)) 520 = true := by decide +kernel
private theorem sAt12From1040 : every (fun i => sAt12 (1040+i)) 520 = true := by decide +kernel
private theorem sAt12From1560 : every (fun i => sAt12 (1560+i)) 305 = true := by decide +kernel
theorem o12 : test 9 10 B09 B09 R J 12 := by
  unfold test entry gate
  apply (Bool.and_eq_true _ _).mpr
  refine ⟨(Bool.and_eq_true _ _).mpr ⟨?_, (@stitch sAt12 1560 305 (@stitch sAt12 1040 520 (@stitch sAt12 520 520 (@stitch sAt12 0 520 (show every sAt12 0 = true from rfl) sAt12From0) sAt12From520) sAt12From1040) sAt12From1560)⟩,(@stitch mAt12 320 202 (@stitch mAt12 0 320 (show every mAt12 0 = true from rfl) mAt12From0) mAt12From320)⟩
  decide +kernel
theorem o13 : test 9 10 B09 B09 R J 13 := by
  unfold test entry; decide +kernel
end Interval.Rotor.Weft.V0910
