import WeftV0910Data
namespace Interval.Rotor.Weft.V0910
open Verify
set_option maxHeartbeats 0
set_option maxRecDepth 500000
private def mAt17 := maincheck coord 9 10 (spot 18 5) (B09 18) (B09 18) (R 18 5) (R 17 5) (J 18 5)
private theorem mAt17From0 : every (fun i => mAt17 (0+i)) 320 = true := by decide +kernel
private theorem mAt17From320 : every (fun i => mAt17 (320+i)) 118 = true := by decide +kernel
private def sAt17 := subcheck coord 9 10 (spot 18 5) (B09 18) (B09 18) (R 18 5) (R 17 5) (J 18 5)
private theorem sAt17From0 : every (fun i => sAt17 (0+i)) 520 = true := by decide +kernel
private theorem sAt17From520 : every (fun i => sAt17 (520+i)) 520 = true := by decide +kernel
private theorem sAt17From1040 : every (fun i => sAt17 (1040+i)) 520 = true := by decide +kernel
private theorem sAt17From1560 : every (fun i => sAt17 (1560+i)) 333 = true := by decide +kernel
theorem o17 : test 9 10 B09 B09 R J 17 := by
  unfold test entry gate
  apply (Bool.and_eq_true _ _).mpr
  refine ⟨(Bool.and_eq_true _ _).mpr ⟨?_, (@stitch sAt17 1560 333 (@stitch sAt17 1040 520 (@stitch sAt17 520 520 (@stitch sAt17 0 520 (show every sAt17 0 = true from rfl) sAt17From0) sAt17From520) sAt17From1040) sAt17From1560)⟩,(@stitch mAt17 320 118 (@stitch mAt17 0 320 (show every mAt17 0 = true from rfl) mAt17From0) mAt17From320)⟩
  decide +kernel
theorem o18 : test 9 10 B09 B09 R J 18 := by
  unfold test entry; decide +kernel
theorem o19 : test 9 10 B09 B09 R J 19 := by
  unfold test entry; decide +kernel
theorem o20 : test 9 10 B09 B09 R J 20 := by
  unfold test entry; decide +kernel
theorem o21 : test 9 10 B09 B09 R J 21 := by
  unfold test entry; decide +kernel
theorem o22 : test 9 10 B09 B09 R J 22 := by
  unfold test entry; decide +kernel
theorem o23 : test 9 10 B09 B09 R J 23 := by
  unfold test entry; decide +kernel
theorem o24 : test 9 10 B09 B09 R J 24 := by
  unfold test entry; decide +kernel
theorem o25 : test 9 10 B09 B09 R J 25 := by
  unfold test entry; decide +kernel
end Interval.Rotor.Weft.V0910
