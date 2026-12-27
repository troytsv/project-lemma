import WeftV1616Data
namespace Interval.Rotor.Weft.V1616
open Verify
set_option maxHeartbeats 0
set_option maxRecDepth 500000
private def mAt21 := maincheck coord 16 16 (spot 22 5) (B16 22) (B16 22) (R 22 5) (R 21 5) (J 22 5)
private theorem mAt21From0 : every (fun i => mAt21 (0+i)) 320 = true := by decide +kernel
private theorem mAt21From320 : every (fun i => mAt21 (320+i)) 320 = true := by decide +kernel
private theorem mAt21From640 : every (fun i => mAt21 (640+i)) 129 = true := by decide +kernel
private def sAt21 := subcheck coord 16 16 (spot 22 5) (B16 22) (B16 22) (R 22 5) (R 21 5) (J 22 5)
private theorem sAt21From0 : every (fun i => sAt21 (0+i)) 520 = true := by decide +kernel
private theorem sAt21From520 : every (fun i => sAt21 (520+i)) 520 = true := by decide +kernel
private theorem sAt21From1040 : every (fun i => sAt21 (1040+i)) 520 = true := by decide +kernel
private theorem sAt21From1560 : every (fun i => sAt21 (1560+i)) 520 = true := by decide +kernel
private theorem sAt21From2080 : every (fun i => sAt21 (2080+i)) 255 = true := by decide +kernel
theorem o21 : test 16 16 B16 B16 R J 21 := by
  unfold test entry gate
  apply (Bool.and_eq_true _ _).mpr
  refine ⟨(Bool.and_eq_true _ _).mpr ⟨?_, (@stitch sAt21 2080 255 (@stitch sAt21 1560 520 (@stitch sAt21 1040 520 (@stitch sAt21 520 520 (@stitch sAt21 0 520 (show every sAt21 0 = true from rfl) sAt21From0) sAt21From520) sAt21From1040) sAt21From1560) sAt21From2080)⟩,(@stitch mAt21 640 129 (@stitch mAt21 320 320 (@stitch mAt21 0 320 (show every mAt21 0 = true from rfl) mAt21From0) mAt21From320) mAt21From640)⟩
  decide +kernel
private def mAt22 := maincheck coord 16 16 (spot 23 5) (B16 23) (B16 23) (R 23 5) (R 22 5) (J 23 5)
private theorem mAt22From0 : every (fun i => mAt22 (0+i)) 320 = true := by decide +kernel
private theorem mAt22From320 : every (fun i => mAt22 (320+i)) 320 = true := by decide +kernel
private theorem mAt22From640 : every (fun i => mAt22 (640+i)) 62 = true := by decide +kernel
private def sAt22 := subcheck coord 16 16 (spot 23 5) (B16 23) (B16 23) (R 23 5) (R 22 5) (J 23 5)
private theorem sAt22From0 : every (fun i => sAt22 (0+i)) 520 = true := by decide +kernel
private theorem sAt22From520 : every (fun i => sAt22 (520+i)) 520 = true := by decide +kernel
private theorem sAt22From1040 : every (fun i => sAt22 (1040+i)) 520 = true := by decide +kernel
private theorem sAt22From1560 : every (fun i => sAt22 (1560+i)) 242 = true := by decide +kernel
theorem o22 : test 16 16 B16 B16 R J 22 := by
  unfold test entry gate
  apply (Bool.and_eq_true _ _).mpr
  refine ⟨(Bool.and_eq_true _ _).mpr ⟨?_, (@stitch sAt22 1560 242 (@stitch sAt22 1040 520 (@stitch sAt22 520 520 (@stitch sAt22 0 520 (show every sAt22 0 = true from rfl) sAt22From0) sAt22From520) sAt22From1040) sAt22From1560)⟩,(@stitch mAt22 640 62 (@stitch mAt22 320 320 (@stitch mAt22 0 320 (show every mAt22 0 = true from rfl) mAt22From0) mAt22From320) mAt22From640)⟩
  decide +kernel
private def mAt23 := maincheck coord 16 16 (spot 24 5) (B16 24) (B16 24) (R 24 5) (R 23 5) (J 24 5)
private theorem mAt23From0 : every (fun i => mAt23 (0+i)) 320 = true := by decide +kernel
private theorem mAt23From320 : every (fun i => mAt23 (320+i)) 251 = true := by decide +kernel
private def sAt23 := subcheck coord 16 16 (spot 24 5) (B16 24) (B16 24) (R 24 5) (R 23 5) (J 24 5)
private theorem sAt23From0 : every (fun i => sAt23 (0+i)) 520 = true := by decide +kernel
private theorem sAt23From520 : every (fun i => sAt23 (520+i)) 520 = true := by decide +kernel
private theorem sAt23From1040 : every (fun i => sAt23 (1040+i)) 154 = true := by decide +kernel
theorem o23 : test 16 16 B16 B16 R J 23 := by
  unfold test entry gate
  apply (Bool.and_eq_true _ _).mpr
  refine ⟨(Bool.and_eq_true _ _).mpr ⟨?_, (@stitch sAt23 1040 154 (@stitch sAt23 520 520 (@stitch sAt23 0 520 (show every sAt23 0 = true from rfl) sAt23From0) sAt23From520) sAt23From1040)⟩,(@stitch mAt23 320 251 (@stitch mAt23 0 320 (show every mAt23 0 = true from rfl) mAt23From0) mAt23From320)⟩
  decide +kernel
end Interval.Rotor.Weft.V1616
