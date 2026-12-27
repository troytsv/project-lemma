import WeftV1212Data
namespace Interval.Rotor.Weft.V1212
open Verify
set_option maxHeartbeats 0
set_option maxRecDepth 500000
theorem o0 : test 12 12 B12 B12 R J 0 := by
  unfold test entry; decide +kernel
theorem o1 : test 12 12 B12 B12 R J 1 := by
  unfold test entry; decide +kernel
theorem o2 : test 12 12 B12 B12 R J 2 := by
  unfold test entry; decide +kernel
theorem o3 : test 12 12 B12 B12 R J 3 := by
  unfold test entry; decide +kernel
private def mAt4 := maincheck coord 12 12 (spot 5 5) (B12 5) (B12 5) (R 5 5) (R 4 5) (J 5 5)
private theorem mAt4From0 : every (fun i => mAt4 (0+i)) 320 = true := by decide +kernel
private theorem mAt4From320 : every (fun i => mAt4 (320+i)) 312 = true := by decide +kernel
private def sAt4 := subcheck coord 12 12 (spot 5 5) (B12 5) (B12 5) (R 5 5) (R 4 5) (J 5 5)
private theorem sAt4From0 : every (fun i => sAt4 (0+i)) 520 = true := by decide +kernel
private theorem sAt4From520 : every (fun i => sAt4 (520+i)) 520 = true := by decide +kernel
private theorem sAt4From1040 : every (fun i => sAt4 (1040+i)) 400 = true := by decide +kernel
theorem o4 : test 12 12 B12 B12 R J 4 := by
  unfold test entry gate
  apply (Bool.and_eq_true _ _).mpr
  refine ⟨(Bool.and_eq_true _ _).mpr ⟨?_, (@stitch sAt4 1040 400 (@stitch sAt4 520 520 (@stitch sAt4 0 520 (show every sAt4 0 = true from rfl) sAt4From0) sAt4From520) sAt4From1040)⟩,(@stitch mAt4 320 312 (@stitch mAt4 0 320 (show every mAt4 0 = true from rfl) mAt4From0) mAt4From320)⟩
  decide +kernel
private def mAt5 := maincheck coord 12 12 (spot 6 5) (B12 6) (B12 6) (R 6 5) (R 5 5) (J 6 5)
private theorem mAt5From0 : every (fun i => mAt5 (0+i)) 320 = true := by decide +kernel
private theorem mAt5From320 : every (fun i => mAt5 (320+i)) 320 = true := by decide +kernel
private theorem mAt5From640 : every (fun i => mAt5 (640+i)) 209 = true := by decide +kernel
private def sAt5 := subcheck coord 12 12 (spot 6 5) (B12 6) (B12 6) (R 6 5) (R 5 5) (J 6 5)
private theorem sAt5From0 : every (fun i => sAt5 (0+i)) 520 = true := by decide +kernel
private theorem sAt5From520 : every (fun i => sAt5 (520+i)) 520 = true := by decide +kernel
private theorem sAt5From1040 : every (fun i => sAt5 (1040+i)) 520 = true := by decide +kernel
private theorem sAt5From1560 : every (fun i => sAt5 (1560+i)) 104 = true := by decide +kernel
theorem o5 : test 12 12 B12 B12 R J 5 := by
  unfold test entry gate
  apply (Bool.and_eq_true _ _).mpr
  refine ⟨(Bool.and_eq_true _ _).mpr ⟨?_, (@stitch sAt5 1560 104 (@stitch sAt5 1040 520 (@stitch sAt5 520 520 (@stitch sAt5 0 520 (show every sAt5 0 = true from rfl) sAt5From0) sAt5From520) sAt5From1040) sAt5From1560)⟩,(@stitch mAt5 640 209 (@stitch mAt5 320 320 (@stitch mAt5 0 320 (show every mAt5 0 = true from rfl) mAt5From0) mAt5From320) mAt5From640)⟩
  decide +kernel
end Interval.Rotor.Weft.V1212
