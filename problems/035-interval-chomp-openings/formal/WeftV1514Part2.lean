import WeftV1514Data
namespace Interval.Rotor.Weft.V1514
open Verify
set_option maxHeartbeats 0
set_option maxRecDepth 500000
private def mAt4 := maincheck coord 15 14 (spot 5 5) (B15 5) (B14 5) (R 5 5) (R 4 5) (J 5 5)
private theorem mAt4From0 : every (fun i => mAt4 (0+i)) 320 = true := by decide +kernel
private theorem mAt4From320 : every (fun i => mAt4 (320+i)) 320 = true := by decide +kernel
private theorem mAt4From640 : every (fun i => mAt4 (640+i)) 320 = true := by decide +kernel
private theorem mAt4From960 : every (fun i => mAt4 (960+i)) 320 = true := by decide +kernel
private theorem mAt4From1280 : every (fun i => mAt4 (1280+i)) 247 = true := by decide +kernel
private def sAt4 := subcheck coord 15 14 (spot 5 5) (B15 5) (B14 5) (R 5 5) (R 4 5) (J 5 5)
private theorem sAt4From0 : every (fun i => sAt4 (0+i)) 520 = true := by decide +kernel
private theorem sAt4From520 : every (fun i => sAt4 (520+i)) 520 = true := by decide +kernel
private theorem sAt4From1040 : every (fun i => sAt4 (1040+i)) 77 = true := by decide +kernel
theorem o4 : test 15 14 B15 B14 R J 4 := by
  unfold test entry gate
  apply (Bool.and_eq_true _ _).mpr
  refine ⟨(Bool.and_eq_true _ _).mpr ⟨?_, (@stitch sAt4 1040 77 (@stitch sAt4 520 520 (@stitch sAt4 0 520 (show every sAt4 0 = true from rfl) sAt4From0) sAt4From520) sAt4From1040)⟩,(@stitch mAt4 1280 247 (@stitch mAt4 960 320 (@stitch mAt4 640 320 (@stitch mAt4 320 320 (@stitch mAt4 0 320 (show every mAt4 0 = true from rfl) mAt4From0) mAt4From320) mAt4From640) mAt4From960) mAt4From1280)⟩
  decide +kernel
private def mAt5 := maincheck coord 15 14 (spot 6 5) (B15 6) (B14 6) (R 6 5) (R 5 5) (J 6 5)
private theorem mAt5From0 : every (fun i => mAt5 (0+i)) 320 = true := by decide +kernel
private theorem mAt5From320 : every (fun i => mAt5 (320+i)) 320 = true := by decide +kernel
private theorem mAt5From640 : every (fun i => mAt5 (640+i)) 320 = true := by decide +kernel
private theorem mAt5From960 : every (fun i => mAt5 (960+i)) 320 = true := by decide +kernel
private theorem mAt5From1280 : every (fun i => mAt5 (1280+i)) 309 = true := by decide +kernel
private def sAt5 := subcheck coord 15 14 (spot 6 5) (B15 6) (B14 6) (R 6 5) (R 5 5) (J 6 5)
private theorem sAt5From0 : every (fun i => sAt5 (0+i)) 520 = true := by decide +kernel
private theorem sAt5From520 : every (fun i => sAt5 (520+i)) 520 = true := by decide +kernel
private theorem sAt5From1040 : every (fun i => sAt5 (1040+i)) 174 = true := by decide +kernel
theorem o5 : test 15 14 B15 B14 R J 5 := by
  unfold test entry gate
  apply (Bool.and_eq_true _ _).mpr
  refine ⟨(Bool.and_eq_true _ _).mpr ⟨?_, (@stitch sAt5 1040 174 (@stitch sAt5 520 520 (@stitch sAt5 0 520 (show every sAt5 0 = true from rfl) sAt5From0) sAt5From520) sAt5From1040)⟩,(@stitch mAt5 1280 309 (@stitch mAt5 960 320 (@stitch mAt5 640 320 (@stitch mAt5 320 320 (@stitch mAt5 0 320 (show every mAt5 0 = true from rfl) mAt5From0) mAt5From320) mAt5From640) mAt5From960) mAt5From1280)⟩
  decide +kernel
end Interval.Rotor.Weft.V1514
