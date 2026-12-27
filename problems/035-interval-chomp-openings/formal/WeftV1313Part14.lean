import WeftV1313Data
namespace Interval.Rotor.Weft.V1313
open Verify
set_option maxHeartbeats 0
set_option maxRecDepth 500000
private def mAt22 := maincheck coord 13 13 (spot 23 5) (B13 23) (B13 23) (R 23 5) (R 22 5) (J 23 5)
private theorem mAt22From0 : every (fun i => mAt22 (0+i)) 320 = true := by decide +kernel
private theorem mAt22From320 : every (fun i => mAt22 (320+i)) 320 = true := by decide +kernel
private theorem mAt22From640 : every (fun i => mAt22 (640+i)) 253 = true := by decide +kernel
private def sAt22 := subcheck coord 13 13 (spot 23 5) (B13 23) (B13 23) (R 23 5) (R 22 5) (J 23 5)
private theorem sAt22From0 : every (fun i => sAt22 (0+i)) 520 = true := by decide +kernel
private theorem sAt22From520 : every (fun i => sAt22 (520+i)) 520 = true := by decide +kernel
private theorem sAt22From1040 : every (fun i => sAt22 (1040+i)) 520 = true := by decide +kernel
private theorem sAt22From1560 : every (fun i => sAt22 (1560+i)) 520 = true := by decide +kernel
private theorem sAt22From2080 : every (fun i => sAt22 (2080+i)) 467 = true := by decide +kernel
theorem o22 : test 13 13 B13 B13 R J 22 := by
  unfold test entry gate
  apply (Bool.and_eq_true _ _).mpr
  refine ⟨(Bool.and_eq_true _ _).mpr ⟨?_, (@stitch sAt22 2080 467 (@stitch sAt22 1560 520 (@stitch sAt22 1040 520 (@stitch sAt22 520 520 (@stitch sAt22 0 520 (show every sAt22 0 = true from rfl) sAt22From0) sAt22From520) sAt22From1040) sAt22From1560) sAt22From2080)⟩,(@stitch mAt22 640 253 (@stitch mAt22 320 320 (@stitch mAt22 0 320 (show every mAt22 0 = true from rfl) mAt22From0) mAt22From320) mAt22From640)⟩
  decide +kernel
private def mAt23 := maincheck coord 13 13 (spot 24 5) (B13 24) (B13 24) (R 24 5) (R 23 5) (J 24 5)
private theorem mAt23From0 : every (fun i => mAt23 (0+i)) 320 = true := by decide +kernel
private theorem mAt23From320 : every (fun i => mAt23 (320+i)) 255 = true := by decide +kernel
private def sAt23 := subcheck coord 13 13 (spot 24 5) (B13 24) (B13 24) (R 24 5) (R 23 5) (J 24 5)
private theorem sAt23From0 : every (fun i => sAt23 (0+i)) 520 = true := by decide +kernel
private theorem sAt23From520 : every (fun i => sAt23 (520+i)) 520 = true := by decide +kernel
private theorem sAt23From1040 : every (fun i => sAt23 (1040+i)) 218 = true := by decide +kernel
theorem o23 : test 13 13 B13 B13 R J 23 := by
  unfold test entry gate
  apply (Bool.and_eq_true _ _).mpr
  refine ⟨(Bool.and_eq_true _ _).mpr ⟨?_, (@stitch sAt23 1040 218 (@stitch sAt23 520 520 (@stitch sAt23 0 520 (show every sAt23 0 = true from rfl) sAt23From0) sAt23From520) sAt23From1040)⟩,(@stitch mAt23 320 255 (@stitch mAt23 0 320 (show every mAt23 0 = true from rfl) mAt23From0) mAt23From320)⟩
  decide +kernel
theorem o24 : test 13 13 B13 B13 R J 24 := by
  unfold test entry; decide +kernel
theorem o25 : test 13 13 B13 B13 R J 25 := by
  unfold test entry; decide +kernel
end Interval.Rotor.Weft.V1313
