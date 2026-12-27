import WeftV0202Data
namespace Interval.Rotor.Weft.V0202
open Verify
set_option maxHeartbeats 0
set_option maxRecDepth 500000
private def mAt27 := maincheck coord 2 2 (spot 28 5) (B02 28) (B02 28) (R 28 5) (R 27 5) (J 28 5)
private theorem mAt27From0 : every (fun i => mAt27 (0+i)) 320 = true := by decide +kernel
private theorem mAt27From320 : every (fun i => mAt27 (320+i)) 224 = true := by decide +kernel
private def sAt27 := subcheck coord 2 2 (spot 28 5) (B02 28) (B02 28) (R 28 5) (R 27 5) (J 28 5)
private theorem sAt27From0 : every (fun i => sAt27 (0+i)) 520 = true := by decide +kernel
private theorem sAt27From520 : every (fun i => sAt27 (520+i)) 520 = true := by decide +kernel
private theorem sAt27From1040 : every (fun i => sAt27 (1040+i)) 167 = true := by decide +kernel
theorem o27 : test 2 2 B02 B02 R J 27 := by
  unfold test entry gate
  apply (Bool.and_eq_true _ _).mpr
  refine ⟨(Bool.and_eq_true _ _).mpr ⟨?_, (@stitch sAt27 1040 167 (@stitch sAt27 520 520 (@stitch sAt27 0 520 (show every sAt27 0 = true from rfl) sAt27From0) sAt27From520) sAt27From1040)⟩,(@stitch mAt27 320 224 (@stitch mAt27 0 320 (show every mAt27 0 = true from rfl) mAt27From0) mAt27From320)⟩
  decide +kernel
private def mAt28 := maincheck coord 2 2 (spot 29 5) (B02 29) (B02 29) (R 29 5) (R 28 5) (J 29 5)
private theorem mAt28From0 : every (fun i => mAt28 (0+i)) 320 = true := by decide +kernel
private theorem mAt28From320 : every (fun i => mAt28 (320+i)) 237 = true := by decide +kernel
private def sAt28 := subcheck coord 2 2 (spot 29 5) (B02 29) (B02 29) (R 29 5) (R 28 5) (J 29 5)
private theorem sAt28From0 : every (fun i => sAt28 (0+i)) 520 = true := by decide +kernel
private theorem sAt28From520 : every (fun i => sAt28 (520+i)) 520 = true := by decide +kernel
private theorem sAt28From1040 : every (fun i => sAt28 (1040+i)) 234 = true := by decide +kernel
theorem o28 : test 2 2 B02 B02 R J 28 := by
  unfold test entry gate
  apply (Bool.and_eq_true _ _).mpr
  refine ⟨(Bool.and_eq_true _ _).mpr ⟨?_, (@stitch sAt28 1040 234 (@stitch sAt28 520 520 (@stitch sAt28 0 520 (show every sAt28 0 = true from rfl) sAt28From0) sAt28From520) sAt28From1040)⟩,(@stitch mAt28 320 237 (@stitch mAt28 0 320 (show every mAt28 0 = true from rfl) mAt28From0) mAt28From320)⟩
  decide +kernel
private def mAt29 := maincheck coord 2 2 (spot 30 5) (B02 30) (B02 30) (R 30 5) (R 29 5) (J 30 5)
private theorem mAt29From0 : every (fun i => mAt29 (0+i)) 320 = true := by decide +kernel
private theorem mAt29From320 : every (fun i => mAt29 (320+i)) 224 = true := by decide +kernel
private def sAt29 := subcheck coord 2 2 (spot 30 5) (B02 30) (B02 30) (R 30 5) (R 29 5) (J 30 5)
private theorem sAt29From0 : every (fun i => sAt29 (0+i)) 520 = true := by decide +kernel
private theorem sAt29From520 : every (fun i => sAt29 (520+i)) 520 = true := by decide +kernel
private theorem sAt29From1040 : every (fun i => sAt29 (1040+i)) 167 = true := by decide +kernel
theorem o29 : test 2 2 B02 B02 R J 29 := by
  unfold test entry gate
  apply (Bool.and_eq_true _ _).mpr
  refine ⟨(Bool.and_eq_true _ _).mpr ⟨?_, (@stitch sAt29 1040 167 (@stitch sAt29 520 520 (@stitch sAt29 0 520 (show every sAt29 0 = true from rfl) sAt29From0) sAt29From520) sAt29From1040)⟩,(@stitch mAt29 320 224 (@stitch mAt29 0 320 (show every mAt29 0 = true from rfl) mAt29From0) mAt29From320)⟩
  decide +kernel
private def mAt30 := maincheck coord 2 2 (spot 31 5) (B02 31) (B02 31) (R 31 5) (R 30 5) (J 31 5)
private theorem mAt30From0 : every (fun i => mAt30 (0+i)) 320 = true := by decide +kernel
private theorem mAt30From320 : every (fun i => mAt30 (320+i)) 237 = true := by decide +kernel
private def sAt30 := subcheck coord 2 2 (spot 31 5) (B02 31) (B02 31) (R 31 5) (R 30 5) (J 31 5)
private theorem sAt30From0 : every (fun i => sAt30 (0+i)) 520 = true := by decide +kernel
private theorem sAt30From520 : every (fun i => sAt30 (520+i)) 520 = true := by decide +kernel
private theorem sAt30From1040 : every (fun i => sAt30 (1040+i)) 234 = true := by decide +kernel
theorem o30 : test 2 2 B02 B02 R J 30 := by
  unfold test entry gate
  apply (Bool.and_eq_true _ _).mpr
  refine ⟨(Bool.and_eq_true _ _).mpr ⟨?_, (@stitch sAt30 1040 234 (@stitch sAt30 520 520 (@stitch sAt30 0 520 (show every sAt30 0 = true from rfl) sAt30From0) sAt30From520) sAt30From1040)⟩,(@stitch mAt30 320 237 (@stitch mAt30 0 320 (show every mAt30 0 = true from rfl) mAt30From0) mAt30From320)⟩
  decide +kernel
end Interval.Rotor.Weft.V0202
