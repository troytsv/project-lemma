import WeftV1212Data
namespace Interval.Rotor.Weft.V1212
open Verify
set_option maxHeartbeats 0
set_option maxRecDepth 500000
private def mAt20 := maincheck coord 12 12 (spot 21 5) (B12 21) (B12 21) (R 21 5) (R 20 5) (J 21 5)
private theorem mAt20From0 : every (fun i => mAt20 (0+i)) 320 = true := by decide +kernel
private theorem mAt20From320 : every (fun i => mAt20 (320+i)) 97 = true := by decide +kernel
private def sAt20 := subcheck coord 12 12 (spot 21 5) (B12 21) (B12 21) (R 21 5) (R 20 5) (J 21 5)
private theorem sAt20From0 : every (fun i => sAt20 (0+i)) 520 = true := by decide +kernel
private theorem sAt20From520 : every (fun i => sAt20 (520+i)) 520 = true := by decide +kernel
private theorem sAt20From1040 : every (fun i => sAt20 (1040+i)) 520 = true := by decide +kernel
private theorem sAt20From1560 : every (fun i => sAt20 (1560+i)) 11 = true := by decide +kernel
theorem o20 : test 12 12 B12 B12 R J 20 := by
  unfold test entry gate
  apply (Bool.and_eq_true _ _).mpr
  refine ⟨(Bool.and_eq_true _ _).mpr ⟨?_, (@stitch sAt20 1560 11 (@stitch sAt20 1040 520 (@stitch sAt20 520 520 (@stitch sAt20 0 520 (show every sAt20 0 = true from rfl) sAt20From0) sAt20From520) sAt20From1040) sAt20From1560)⟩,(@stitch mAt20 320 97 (@stitch mAt20 0 320 (show every mAt20 0 = true from rfl) mAt20From0) mAt20From320)⟩
  decide +kernel
theorem o21 : test 12 12 B12 B12 R J 21 := by
  unfold test entry; decide +kernel
theorem o22 : test 12 12 B12 B12 R J 22 := by
  unfold test entry; decide +kernel
theorem o23 : test 12 12 B12 B12 R J 23 := by
  unfold test entry; decide +kernel
theorem o24 : test 12 12 B12 B12 R J 24 := by
  unfold test entry; decide +kernel
theorem o25 : test 12 12 B12 B12 R J 25 := by
  unfold test entry; decide +kernel
theorem o26 : test 12 12 B12 B12 R J 26 := by
  unfold test entry; decide +kernel
theorem o27 : test 12 12 B12 B12 R J 27 := by
  unfold test entry; decide +kernel
theorem o28 : test 12 12 B12 B12 R J 28 := by
  unfold test entry; decide +kernel
theorem o29 : test 12 12 B12 B12 R J 29 := by
  unfold test entry; decide +kernel
theorem o30 : test 12 12 B12 B12 R J 30 := by
  unfold test entry; decide +kernel
theorem o31 : test 12 12 B12 B12 R J 31 := by
  unfold test entry; decide +kernel
theorem o32 : test 12 12 B12 B12 R J 32 := by
  unfold test entry; decide +kernel
end Interval.Rotor.Weft.V1212
