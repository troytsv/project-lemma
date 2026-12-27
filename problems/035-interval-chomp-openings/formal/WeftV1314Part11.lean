import WeftV1314Data
namespace Interval.Rotor.Weft.V1314
open Verify
set_option maxHeartbeats 0
set_option maxRecDepth 500000
private def mAt22 := maincheck coord 13 14 (spot 23 5) (B13 23) (B13 23) (R 23 5) (R 22 5) (J 23 5)
private theorem mAt22From0 : every (fun i => mAt22 (0+i)) 320 = true := by decide +kernel
private theorem mAt22From320 : every (fun i => mAt22 (320+i)) 320 = true := by decide +kernel
private theorem mAt22From640 : every (fun i => mAt22 (640+i)) 33 = true := by decide +kernel
private def sAt22 := subcheck coord 13 14 (spot 23 5) (B13 23) (B13 23) (R 23 5) (R 22 5) (J 23 5)
private theorem sAt22From0 : every (fun i => sAt22 (0+i)) 520 = true := by decide +kernel
private theorem sAt22From520 : every (fun i => sAt22 (520+i)) 520 = true := by decide +kernel
private theorem sAt22From1040 : every (fun i => sAt22 (1040+i)) 315 = true := by decide +kernel
theorem o22 : test 13 14 B13 B13 R J 22 := by
  unfold test entry gate
  apply (Bool.and_eq_true _ _).mpr
  refine ⟨(Bool.and_eq_true _ _).mpr ⟨?_, (@stitch sAt22 1040 315 (@stitch sAt22 520 520 (@stitch sAt22 0 520 (show every sAt22 0 = true from rfl) sAt22From0) sAt22From520) sAt22From1040)⟩,(@stitch mAt22 640 33 (@stitch mAt22 320 320 (@stitch mAt22 0 320 (show every mAt22 0 = true from rfl) mAt22From0) mAt22From320) mAt22From640)⟩
  decide +kernel
theorem o23 : test 13 14 B13 B13 R J 23 := by
  unfold test entry; decide +kernel
theorem o24 : test 13 14 B13 B13 R J 24 := by
  unfold test entry; decide +kernel
theorem o25 : test 13 14 B13 B13 R J 25 := by
  unfold test entry; decide +kernel
theorem o26 : test 13 14 B13 B13 R J 26 := by
  unfold test entry; decide +kernel
theorem o27 : test 13 14 B13 B13 R J 27 := by
  unfold test entry; decide +kernel
theorem o28 : test 13 14 B13 B13 R J 28 := by
  unfold test entry; decide +kernel
theorem o29 : test 13 14 B13 B13 R J 29 := by
  unfold test entry; decide +kernel
theorem o30 : test 13 14 B13 B13 R J 30 := by
  unfold test entry; decide +kernel
theorem o31 : test 13 14 B13 B13 R J 31 := by
  unfold test entry; decide +kernel
theorem o32 : test 13 14 B13 B13 R J 32 := by
  unfold test entry; decide +kernel
theorem o33 : test 13 14 B13 B13 R J 33 := by
  unfold test entry; decide +kernel
end Interval.Rotor.Weft.V1314
