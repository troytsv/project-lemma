import WeftV0910Data
namespace Interval.Rotor.Weft.V0910
open Verify
set_option maxHeartbeats 0
set_option maxRecDepth 500000
theorem o0 : test 9 10 B09 B09 R J 0 := by
  unfold test entry; decide +kernel
theorem o1 : test 9 10 B09 B09 R J 1 := by
  unfold test entry; decide +kernel
theorem o2 : test 9 10 B09 B09 R J 2 := by
  unfold test entry; decide +kernel
theorem o3 : test 9 10 B09 B09 R J 3 := by
  unfold test entry; decide +kernel
theorem o4 : test 9 10 B09 B09 R J 4 := by
  unfold test entry; decide +kernel
theorem o5 : test 9 10 B09 B09 R J 5 := by
  unfold test entry; decide +kernel
theorem o6 : test 9 10 B09 B09 R J 6 := by
  unfold test entry; decide +kernel
theorem o7 : test 9 10 B09 B09 R J 7 := by
  unfold test entry; decide +kernel
private def mAt8 := maincheck coord 9 10 (spot 9 5) (B09 9) (B09 9) (R 9 5) (R 8 5) (J 9 5)
private theorem mAt8From0 : every (fun i => mAt8 (0+i)) 320 = true := by decide +kernel
private theorem mAt8From320 : every (fun i => mAt8 (320+i)) 199 = true := by decide +kernel
private def sAt8 := subcheck coord 9 10 (spot 9 5) (B09 9) (B09 9) (R 9 5) (R 8 5) (J 9 5)
private theorem sAt8From0 : every (fun i => sAt8 (0+i)) 520 = true := by decide +kernel
private theorem sAt8From520 : every (fun i => sAt8 (520+i)) 520 = true := by decide +kernel
private theorem sAt8From1040 : every (fun i => sAt8 (1040+i)) 520 = true := by decide +kernel
private theorem sAt8From1560 : every (fun i => sAt8 (1560+i)) 323 = true := by decide +kernel
theorem o8 : test 9 10 B09 B09 R J 8 := by
  unfold test entry gate
  apply (Bool.and_eq_true _ _).mpr
  refine ⟨(Bool.and_eq_true _ _).mpr ⟨?_, (@stitch sAt8 1560 323 (@stitch sAt8 1040 520 (@stitch sAt8 520 520 (@stitch sAt8 0 520 (show every sAt8 0 = true from rfl) sAt8From0) sAt8From520) sAt8From1040) sAt8From1560)⟩,(@stitch mAt8 320 199 (@stitch mAt8 0 320 (show every mAt8 0 = true from rfl) mAt8From0) mAt8From320)⟩
  decide +kernel
end Interval.Rotor.Weft.V0910
