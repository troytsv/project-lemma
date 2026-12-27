import WeftV0909Data
namespace Interval.Rotor.Weft.V0909
open Verify
set_option maxHeartbeats 0
set_option maxRecDepth 500000
private def mAt13 := maincheck coord 9 9 (spot 14 5) (B09 14) (B09 14) (R 14 5) (R 13 5) (J 14 5)
private theorem mAt13From0 : every (fun i => mAt13 (0+i)) 320 = true := by decide +kernel
private theorem mAt13From320 : every (fun i => mAt13 (320+i)) 320 = true := by decide +kernel
private theorem mAt13From640 : every (fun i => mAt13 (640+i)) 43 = true := by decide +kernel
private def sAt13 := subcheck coord 9 9 (spot 14 5) (B09 14) (B09 14) (R 14 5) (R 13 5) (J 14 5)
private theorem sAt13From0 : every (fun i => sAt13 (0+i)) 520 = true := by decide +kernel
private theorem sAt13From520 : every (fun i => sAt13 (520+i)) 520 = true := by decide +kernel
private theorem sAt13From1040 : every (fun i => sAt13 (1040+i)) 520 = true := by decide +kernel
private theorem sAt13From1560 : every (fun i => sAt13 (1560+i)) 520 = true := by decide +kernel
private theorem sAt13From2080 : every (fun i => sAt13 (2080+i)) 513 = true := by decide +kernel
theorem o13 : test 9 9 B09 B09 R J 13 := by
  unfold test entry gate
  apply (Bool.and_eq_true _ _).mpr
  refine ⟨(Bool.and_eq_true _ _).mpr ⟨?_, (@stitch sAt13 2080 513 (@stitch sAt13 1560 520 (@stitch sAt13 1040 520 (@stitch sAt13 520 520 (@stitch sAt13 0 520 (show every sAt13 0 = true from rfl) sAt13From0) sAt13From520) sAt13From1040) sAt13From1560) sAt13From2080)⟩,(@stitch mAt13 640 43 (@stitch mAt13 320 320 (@stitch mAt13 0 320 (show every mAt13 0 = true from rfl) mAt13From0) mAt13From320) mAt13From640)⟩
  decide +kernel
private def mAt14 := maincheck coord 9 9 (spot 15 5) (B09 15) (B09 15) (R 15 5) (R 14 5) (J 15 5)
private theorem mAt14From0 : every (fun i => mAt14 (0+i)) 320 = true := by decide +kernel
private theorem mAt14From320 : every (fun i => mAt14 (320+i)) 320 = true := by decide +kernel
private theorem mAt14From640 : every (fun i => mAt14 (640+i)) 211 = true := by decide +kernel
private def sAt14 := subcheck coord 9 9 (spot 15 5) (B09 15) (B09 15) (R 15 5) (R 14 5) (J 15 5)
private theorem sAt14From0 : every (fun i => sAt14 (0+i)) 520 = true := by decide +kernel
private theorem sAt14From520 : every (fun i => sAt14 (520+i)) 520 = true := by decide +kernel
private theorem sAt14From1040 : every (fun i => sAt14 (1040+i)) 520 = true := by decide +kernel
private theorem sAt14From1560 : every (fun i => sAt14 (1560+i)) 520 = true := by decide +kernel
private theorem sAt14From2080 : every (fun i => sAt14 (2080+i)) 520 = true := by decide +kernel
private theorem sAt14From2600 : every (fun i => sAt14 (2600+i)) 520 = true := by decide +kernel
private theorem sAt14From3120 : every (fun i => sAt14 (3120+i)) 204 = true := by decide +kernel
theorem o14 : test 9 9 B09 B09 R J 14 := by
  unfold test entry gate
  apply (Bool.and_eq_true _ _).mpr
  refine ⟨(Bool.and_eq_true _ _).mpr ⟨?_, (@stitch sAt14 3120 204 (@stitch sAt14 2600 520 (@stitch sAt14 2080 520 (@stitch sAt14 1560 520 (@stitch sAt14 1040 520 (@stitch sAt14 520 520 (@stitch sAt14 0 520 (show every sAt14 0 = true from rfl) sAt14From0) sAt14From520) sAt14From1040) sAt14From1560) sAt14From2080) sAt14From2600) sAt14From3120)⟩,(@stitch mAt14 640 211 (@stitch mAt14 320 320 (@stitch mAt14 0 320 (show every mAt14 0 = true from rfl) mAt14From0) mAt14From320) mAt14From640)⟩
  decide +kernel
end Interval.Rotor.Weft.V0909
